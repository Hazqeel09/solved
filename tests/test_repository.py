import ast
import copy
import json
import shutil
import tempfile
import unittest
from pathlib import Path

from scripts.catalogue_io import dump_catalogue
from scripts.check_catalogue import ROOT, check_links, contents, mentioned, unique_object, validate
from scripts.check_formalization import parse_axioms
from scripts.lean_decls import declarations, forbidden_constructs, strip_comments
from scripts.lean_registry import cited_theorems, unreachable_modules


class RepositoryTests(unittest.TestCase):
    def setUp(self):
        self.data = json.loads((ROOT / "catalogue.json").read_text())

    def test_catalogue_and_navigation(self):
        entries = validate(self.data, ROOT)
        self.assertEqual((ROOT / "CONTENTS.md").read_text(), contents(entries))
        check_links(ROOT)

    def test_invalid_metadata(self):
        mutations = [
            lambda d: d["entries"].append(copy.deepcopy(d["entries"][0])),
            lambda d: d["entries"][0].update(status="accepted-without-review"),
            lambda d: d["entries"][0].update(status="reviewed-proof"),
            lambda d: d["entries"][0].update(review="independently-reviewed"),
            lambda d: d["entries"][0].update(proof="../exterior.md"),
            lambda d: d["entries"][0].update(tests=["test_missing.py"]),
            lambda d: d["entries"][0].update(dependencies=["absent"]),
            lambda d: d["entries"][0].update(dependencies=[d["entries"][0]["id"]]),
            lambda d: d["entries"][0].update(sources=[{"url": "file:///exterior"}]),
            lambda d: d["entries"][0]["formalization"].update(
                status="complete", files=["lean/Compression.lean"]
            ),
            lambda d: d["entries"][0]["formalization"].update(
                status="none", files=["lean/Compression.lean"]
            ),
            lambda d: d["entries"][0].update(status="finite-verification", tests=[]),
            lambda d: d["entries"][0].update(source_digest="not-a-digest"),
            lambda d: d["entries"][0].update(source_digest="A" * 64),
            lambda d: d["entries"][0].update(novelty="groundbreaking"),
            lambda d: d["entries"][0].pop("novelty"),
            lambda d: d["entries"][0]["sources"][0].pop("title"),
            lambda d: d["entries"][0]["formalization"].update(extra=True),
            lambda d: d["entries"][0]["sources"][0].update(title=" "),
            lambda d: d["entries"][0]["sources"][0].update(recorded="26 Nov 2026"),
            lambda d: d["entries"][0]["sources"][0].update(doi="10.1/x"),
            lambda d: d["entries"][0].update(tests=["test_math.py", "test_math.py"]),
            lambda d: d.update(comment="unvalidated"),
        ]
        for change in mutations:
            data = copy.deepcopy(self.data)
            change(data)
            with self.assertRaises(ValueError):
                validate(data, ROOT)
        with self.assertRaises(ValueError):
            json.loads('{"a": 1, "a": 2}', object_pairs_hook=unique_object)

    def test_complete_formalization_names_the_actual_statements(self):
        for names in (
            None,
            [],
            ["SolvedInstability.absent"],
            ["SolvedControls.no_descending"],
            [True],
        ):
            data = copy.deepcopy(self.data)
            entry = next(e for e in data["entries"] if e["id"] == "square-instability")
            entry["formalization"]["theorems"] = names
            with self.assertRaises(ValueError):
                validate(data, ROOT)

    def test_cited_theorems_are_declared_and_named(self):
        def entry(data, slug):
            return next(e for e in data["entries"] if e["id"] == slug)

        def cite(slug, name):
            return lambda d: entry(d, slug)["formalization"]["theorems"].append(name)

        cases = [
            # declared in another module of the same project
            cite("certification-samples", "Solved.Stats.Ranking.finAUC_le_tv_ceiling"),
            # cited twice
            cite("certification-samples", "Solved.Stats.Certification.zero_violation_iff"),
            # declared in a cited module, but named in neither the manuscript nor the
            # statement correspondence
            cite("certification-samples", "Solved.Stats.finKL_prod"),
            # private declarations cannot be cited
            cite("distribution-shift-barriers", "Solved.Stats.Shift.finMean_sub_const"),
            # modules of both Lean projects in one entry
            lambda d: entry(d, "certification-samples")["formalization"]["files"].append(
                "lean/Compression.lean"
            ),
            # a correspondence at another entry's path
            lambda d: entry(d, "certification-samples")["formalization"].update(
                statement_correspondence="results/square-instability/FORMALIZATION.md"
            ),
            # a non-Lean formalization file
            lambda d: entry(d, "certification-samples")["formalization"]["files"].append(
                "catalogue.json"
            ),
            # theorems without formalization files
            lambda d: entry(d, "informative-cycles")["formalization"].update(theorems=["X.y"]),
        ]
        for change in cases:
            data = copy.deepcopy(self.data)
            change(data)
            with self.assertRaises(ValueError):
                validate(data, ROOT)

    def test_mentioned_matches_whole_identifiers(self):
        self.assertTrue(mentioned("A.B.foo", "see `A.B.foo` and"))
        self.assertTrue(mentioned("A.B.foo", "short name foo here"))
        self.assertFalse(mentioned("A.B.foo", "foo_bar and foo' and barfoo"))

    def test_catalogue_file_is_canonical(self):
        text = (ROOT / "catalogue.json").read_text()
        self.assertEqual(text, dump_catalogue(json.loads(text)))

    def test_registry_lists_each_cited_theorem_once_in_declaration_order(self):
        modules = cited_theorems(self.data["entries"], ROOT)
        names = [name for theorems in modules.values() for name in theorems]
        self.assertEqual(len(names), len(set(names)))
        registry = json.loads((ROOT / "docs/formalization-mathlib.json").read_text())
        self.assertEqual(
            [(m["file"], m["theorems"]) for m in registry["modules"]], list(modules.items())
        )
        for path, theorems in modules.items():
            lines = declarations((ROOT / path).read_text())
            self.assertEqual(theorems, sorted(theorems, key=lines.__getitem__))

    def test_missing_and_external_local_links(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            p = root / "README.md"
            p.write_text(
                "[ok](https://example.org) [self](README.md)\n```sh\n[code](missing)\n```\n"
            )
            check_links(root)
            p.write_text("Inline `[j=k](1-rho)` and ``x `[a](b)` y`` are code, not links.\n")
            check_links(root)
            for link in ("missing.md", "../outside.md"):
                p.write_text(f"[bad]({link})\n")
                with self.assertRaises(ValueError):
                    check_links(root)

    def test_axiom_audit_is_complete_and_rejects_untrusted_axioms(self):
        output = "'A.one' depends on axioms: [propext, Quot.sound]\n'A.two' does not depend on any axioms\n"
        self.assertEqual(parse_axioms(output, ["A.one", "A.two"])["A.two"], [])
        for invalid in (
            output.replace("Quot.sound", "sorryAx"),
            output.replace("Quot.sound", "Project.guess"),
            output.splitlines()[0],
            output + output,
        ):
            with self.assertRaises(ValueError):
                parse_axioms(invalid, ["A.one", "A.two"])


class LeanDeclarationTests(unittest.TestCase):
    def test_namespaces_sections_and_modifiers(self):
        source = "\n".join(
            [
                "namespace A.B",
                "theorem one : True := trivial",
                "@[simp] lemma two : True := trivial",
                "protected theorem three : True := trivial",
                "private theorem hidden : True := trivial",
                "noncomputable section",
                "theorem four : True := trivial",
                "end",
                "section Inner",
                "theorem C.five : True := trivial",
                "end Inner",
                "namespace D",
                "theorem six : True := trivial",
                "end D",
                "end A.B",
                "theorem top : True := trivial",
                "mutual",
                "theorem m1 : True := trivial",
                "end",
            ]
        )
        self.assertEqual(
            sorted(declarations(source)),
            ["A.B.C.five", "A.B.D.six", "A.B.four", "A.B.one", "A.B.three", "A.B.two", "m1", "top"],
        )
        self.assertEqual(declarations(source)["A.B.one"], 2)

    def test_comments_and_strings_do_not_declare(self):
        source = "\n".join(
            [
                "/- theorem fake : True := trivial",
                "   /- nested theorem fake2 -/ still a comment -/",
                "-- theorem fake3 : True := trivial",
                'def s := "theorem fake4 \\" escaped"',
                "  theorem indented : True := trivial",
                "theorem real : True := trivial",
            ]
        )
        self.assertEqual(declarations(source), {"real": 6})
        self.assertNotIn("fake", strip_comments(source))

    def test_rejects_malformed_scopes(self):
        for source in (
            "namespace A\ntheorem t : True := trivial\n",
            "namespace A\nend B\n",
            "end\n",
            "/- unterminated",
            "theorem t : True := trivial\ntheorem t : True := trivial\n",
        ):
            with self.assertRaises(ValueError, msg=source):
                declarations(source)

    def test_forbidden_constructs(self):
        clean = "theorem t : True := trivial -- sorry\n/- native_decide -/\n"
        self.assertEqual(forbidden_constructs(clean), [])
        self.assertEqual(forbidden_constructs('def s := "uses sorry and axiom"'), [])
        for code, name in (
            ("theorem t : False := sorry", "sorry"),
            ("theorem t : 1 = 1 := by native_decide", "native_decide"),
            ("axiom cheat : False", "axiom"),
            ("private axiom cheat : False", "axiom"),
            ("@[implemented_by f] def g := 1", "implemented_by"),
            ('@[extern "c"] def g := 1', "extern"),
            ("unsafe def g := 1", "unsafe"),
            ("set_option debug.skipKernelTC true", "debug.skipKernelTC"),
            ("theorem t : True := Lean.ofReduceBool _ _ rfl", "Lean.ofReduceBool"),
        ):
            self.assertIn(name, forbidden_constructs(code), msg=code)


class SourceTitleTests(unittest.TestCase):
    def test_titles_match_after_normalization(self):
        from scripts.check_sources import titles_match

        self.assertTrue(
            titles_match(
                "Conformal prediction beyond exchangeability",
                "Conformal Prediction Beyond Exchangeability",
            )
        )
        self.assertTrue(
            titles_match(
                "Über die Rolle des $\\alpha$-Zerfalls", "Uber die Rolle des alpha-Zerfalls"
            )
        )
        self.assertTrue(
            titles_match(
                "A mathematical theory of communication", "A Mathematical Theory of Communication"
            )
        )
        self.assertFalse(
            titles_match(
                "On separation by spherical surfaces",
                "Another Topological Equivalent of the Axiom of Choice",
            )
        )
        self.assertFalse(titles_match("", "Anything"))

    def test_resolvable_url_forms(self):
        from scripts.check_sources import ARXIV, DOI

        self.assertEqual(
            DOI.match("https://doi.org/10.1214/23-AOS2276").group(1), "10.1214/23-AOS2276"
        )
        self.assertEqual(ARXIV.match("https://arxiv.org/abs/2407.14503v2").group(1), "2407.14503")
        self.assertEqual(ARXIV.match("https://arxiv.org/pdf/2407.14503.pdf").group(1), "2407.14503")
        self.assertIsNone(DOI.match("https://example.org/10.1214/x"))

    def resolver(self, responses):
        """A Resolver over canned responses: url substring -> bytes, NotFound or Unreachable."""
        from scripts.check_sources import Resolver

        calls = []

        def fetch(url, accept):
            calls.append(url)
            for key, value in responses.items():
                if key in url:
                    if isinstance(value, Exception):
                        raise value
                    return value
            raise AssertionError(f"unexpected request {url}")

        return Resolver(fetch=fetch, sleep=lambda s: None), calls

    def test_doi_falls_back_from_crossref_to_datacite(self):
        from scripts.check_sources import NotFound, check

        datacite = {"data": {"attributes": {"titles": [{"title": "Solving the MCM problem"}]}}}
        resolver, calls = self.resolver(
            {"api.crossref.org": NotFound("x"), "api.datacite.org": json.dumps(datacite).encode()}
        )
        entries = [
            {
                "id": "e",
                "sources": [
                    {
                        "url": "https://doi.org/10.4230/LIPIcs.CP.2026.11",
                        "title": "Solving the MCM problem",
                    }
                ],
            }
        ]
        results = check(entries, resolver, 0)
        self.assertEqual(len(results["MATCH"]), 1)
        self.assertTrue(any("api.datacite.org" in c for c in calls))

    def test_missing_doi_and_doi_without_metadata_are_distinguished(self):
        from scripts.check_sources import NotFound, check

        entries = [{"id": "e", "sources": [{"url": "https://doi.org/10.1000/x", "title": "T"}]}]
        missing, _ = self.resolver(
            {
                "api.crossref.org": NotFound("x"),
                "api.datacite.org": NotFound("x"),
                "doi.org/api/handles": NotFound("x"),
            }
        )
        self.assertEqual(len(check(entries, missing, 0)["MISSING"]), 1)
        exists, _ = self.resolver(
            {
                "api.crossref.org": NotFound("x"),
                "api.datacite.org": NotFound("x"),
                "doi.org/api/handles": b'{"responseCode": 1}',
            }
        )
        self.assertEqual(len(check(entries, exists, 0)["UNCHECKED"]), 1)

    def test_network_failure_is_unresolved_not_a_mismatch(self):
        from scripts.check_sources import Unreachable, check

        resolver, _ = self.resolver({"api.crossref.org": Unreachable("HTTP 429")})
        entries = [{"id": "e", "sources": [{"url": "https://doi.org/10.1000/x", "title": "T"}]}]
        results = check(entries, resolver, 0)
        self.assertEqual((len(results["UNRESOLVED"]), len(results["MISMATCH"])), (1, 0))

    def test_arxiv_ids_are_batched_and_versions_ignored(self):
        from scripts.check_sources import check

        feed = (
            '<feed xmlns="http://www.w3.org/2005/Atom">'
            "<entry><id>http://arxiv.org/abs/2407.14503v2</id><title>Right   title</title></entry>"
            "<entry><id>http://arxiv.org/abs/1212.2549v1</id><title>Other</title></entry></feed>"
        ).encode()
        resolver, calls = self.resolver({"export.arxiv.org": feed})
        entries = [
            {
                "id": "a",
                "sources": [{"url": "https://arxiv.org/abs/2407.14503v1", "title": "Right title"}],
            },
            {"id": "b", "sources": [{"url": "https://arxiv.org/abs/1212.2549", "title": "Wrong"}]},
            {"id": "c", "sources": [{"url": "https://arxiv.org/abs/9999.99999", "title": "Gone"}]},
        ]
        results = check(entries, resolver, 0)
        self.assertEqual(len(calls), 1)  # one batched request for three ids
        self.assertEqual([len(results[k]) for k in ("MATCH", "MISMATCH", "MISSING")], [1, 1, 1])

    def test_http_fetch_retries_rate_limits_with_retry_after(self):
        import email.message
        import urllib.error
        from unittest import mock

        from scripts import check_sources

        headers = email.message.Message()
        headers["Retry-After"] = "7"
        limited = urllib.error.HTTPError("u", 429, "Too Many Requests", headers, None)
        ok = mock.MagicMock()
        ok.__enter__.return_value.read.return_value = b"body"
        sleeps = []
        with mock.patch.object(check_sources.urllib.request, "urlopen", side_effect=[limited, ok]):
            self.assertEqual(
                check_sources.http_fetch("https://example.org/r", "*/*", sleep=sleeps.append),
                b"body",
            )
        self.assertEqual(sleeps, [7.0])
        missing = urllib.error.HTTPError("u", 404, "Not Found", headers, None)
        with mock.patch.object(check_sources.urllib.request, "urlopen", side_effect=[missing]):
            with self.assertRaises(check_sources.NotFound):
                check_sources.http_fetch("https://example.org/r", "*/*", sleep=sleeps.append)
        with mock.patch.object(check_sources.urllib.request, "urlopen", side_effect=[limited] * 5):
            with self.assertRaises(check_sources.Unreachable):
                check_sources.http_fetch("https://example.org/r", "*/*", sleep=lambda s: None)


# Files exempt from the guard below.  Intentionally empty: no file may assign mpmath precision.
PRECISION_GUARD_SKIPPED_FILES: tuple[str, ...] = ()
PRECISION_GUARD_DIRECTORIES = ("tests", "solved", "scripts", "checks")
PRECISION_ATTRIBUTES = frozenset({"dps", "prec"})


def global_precision_assignments(source: str, filename: str = "<string>") -> list[int]:
    """Line numbers of assignments to a ``.dps`` or ``.prec`` attribute (plain, annotated or
    augmented, including tuple and starred targets).  mpmath precision is process-global, so
    assigning it leaks across modules; use ``mpmath.workdps``/``workprec`` or
    ``solved.mpmath_scope.iv_workdps``/``iv_workprec`` instead."""

    def attribute_targets(node: ast.expr):
        if isinstance(node, ast.Attribute):
            yield node
        elif isinstance(node, (ast.Tuple, ast.List)):
            for element in node.elts:
                yield from attribute_targets(element)
        elif isinstance(node, ast.Starred):
            yield from attribute_targets(node.value)

    lines = []
    for node in ast.walk(ast.parse(source, filename)):
        if isinstance(node, ast.Assign):
            targets = node.targets
        elif isinstance(node, (ast.AugAssign, ast.AnnAssign)):
            targets = [node.target]
        else:
            continue
        for target in targets:
            lines.extend(
                t.lineno for t in attribute_targets(target) if t.attr in PRECISION_ATTRIBUTES
            )
    return sorted(lines)


class PrecisionIsolationTests(unittest.TestCase):
    def test_guard_detects_global_precision_assignments(self):
        source = (
            "import mpmath\n"
            "from mpmath import iv, mp\n"
            "iv.dps = 40\n"
            "def f():\n"
            "    mp.prec = 80\n"
            "    mpmath.mp.dps = 30\n"
            "    mpmath.iv.prec += 1\n"
            "    mp.mp.dps: int = 5\n"
            "    iv.dps, x = 3, 4\n"
        )
        self.assertEqual(global_precision_assignments(source), [3, 5, 6, 7, 8, 9])

    def test_guard_accepts_scoped_precision_and_reads(self):
        source = (
            "import mpmath\n"
            "from mpmath import iv, mp\n"
            "from solved.mpmath_scope import iv_workdps\n"
            "@mpmath.workdps(30)\n"
            "def f():\n"
            "    with iv_workdps(40):\n"
            "        d = iv.dps + mp.prec\n"
            "    obj.digits = 3\n"
            "    return d\n"
        )
        self.assertEqual(global_precision_assignments(source), [])

    def test_no_global_mpmath_precision_assignment_in_repository(self):
        offenders = []
        for directory in PRECISION_GUARD_DIRECTORIES:
            for path in sorted((ROOT / directory).glob("*.py")):
                relative = path.relative_to(ROOT).as_posix()
                if relative in PRECISION_GUARD_SKIPPED_FILES:
                    continue
                offenders.extend(
                    f"{relative}:{line}"
                    for line in global_precision_assignments(path.read_text(), relative)
                )
        self.assertEqual(
            offenders,
            [],
            "assign no mpmath precision globally; use workdps/workprec/iv_workdps scopes",
        )


class ImportClosureTests(unittest.TestCase):
    def tree(self, files):
        root = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, root)
        for name, text in files.items():
            path = root / "formal" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        return root

    def test_reports_modules_outside_the_import_closure(self):
        root = self.tree(
            {
                "Formal.lean": "import Formal.A\n-- import Formal.C\n/- import Formal.D -/\n",
                "Formal/A.lean": "import Mathlib\nimport Formal.Sub.B\n",
                "Formal/Sub/B.lean": "theorem t : True := trivial\n",
                "Formal/C.lean": "",
                "Formal/D.lean": "",
            }
        )
        self.assertEqual(unreachable_modules(root), ["Formal.C", "Formal.D"])

    def test_repository_root_imports_every_module(self):
        self.assertEqual(unreachable_modules(ROOT), [])
