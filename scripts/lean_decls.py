"""Theorem declarations of a Lean 4 source file, with their fully qualified names.

The repository's checks need to know which theorems a file declares and under which namespace,
without running Lean. This reads the command structure that the formal projects use:
`namespace`, `section`, `noncomputable section`, `mutual` and `end` scopes, nested block comments,
line comments, string literals, attributes and declaration modifiers. Private declarations are
excluded, because Lean mangles their names and they cannot be cited.
"""

import re

_SCOPE = re.compile(r"^(?:noncomputable\s+)?section(?:\s+([A-Za-z_][\w.']*))?\s*$")
_NAMESPACE = re.compile(r"^namespace\s+([A-Za-z_][\w.']*)\s*$")
_END = re.compile(r"^end(?:\s+([A-Za-z_][\w.']*))?\s*$")
_DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|nonrec|unsafe|partial)\s+)*"
    r"(theorem|lemma)\s+([A-Za-z_][\w.'₀-₉]*)"
)
_MODIFIERS = re.compile(r"^(?:@\[[^\]]*\]\s*)*((?:(?:private|protected|noncomputable|nonrec)\s+)*)")


def strip_comments(source):
    """Blank out comments and string literals, keeping line breaks so line numbers survive."""
    out = []
    i, depth, n = 0, 0, len(source)
    while i < n:
        two = source[i : i + 2]
        if depth:
            if two == "/-":
                depth += 1
                i += 2
            elif two == "-/":
                depth -= 1
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
            continue
        if two == "/-":
            depth = 1
            i += 2
        elif two == "--":
            while i < n and source[i] != "\n":
                i += 1
        elif source[i] == '"':
            i += 1
            while i < n and source[i] != '"':
                i += 2 if source[i] == "\\" else 1
            i += 1
            out.append('""')
        else:
            out.append(source[i])
            i += 1
    if depth:
        raise ValueError("unterminated block comment")
    return "".join(out)


def declarations(source):
    """Map each public theorem or lemma's fully qualified name to its 1-based line number."""
    scopes = []  # ("namespace", name) or ("section", name or "") or ("mutual", "")
    found = {}
    for number, raw in enumerate(strip_comments(source).splitlines(), start=1):
        line = raw.strip()
        if not line:
            continue
        if m := _NAMESPACE.match(line):
            scopes.append(("namespace", m.group(1)))
            continue
        if m := _SCOPE.match(line):
            scopes.append(("section", m.group(1) or ""))
            continue
        if line == "mutual":
            scopes.append(("mutual", ""))
            continue
        if m := _END.match(line):
            name = m.group(1) or ""
            if not scopes:
                raise ValueError(f"line {number}: `end` without an open scope")
            kind, opened = scopes.pop()
            if opened != name:
                raise ValueError(f"line {number}: `end {name}` closes `{kind} {opened}`")
            continue
        if raw[:1].isspace() and scopes[-1:] != [("mutual", "")]:
            continue  # only top-level commands (or members of a mutual block) declare theorems
        m = _DECL.match(line)
        if not m:
            continue
        if "private" in _MODIFIERS.match(line).group(1).split():
            continue
        prefix = ".".join(name for kind, name in scopes if kind == "namespace")
        full = f"{prefix}.{m.group(2)}" if prefix else m.group(2)
        if full in found:
            raise ValueError(f"line {number}: duplicate declaration {full}")
        found[full] = number
    if any(kind == "namespace" for kind, _ in scopes):
        raise ValueError("unclosed namespace at end of file")
    return found


def forbidden_constructs(source):
    """Commands that would weaken the kernel guarantee if they appeared in a formal module."""
    code = strip_comments(source)
    patterns = {
        "sorry": r"\bsorry\b",
        "admit": r"\badmit\b",
        "native_decide": r"\bnative_decide\b",
        "axiom": r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*axiom\b",
        "implemented_by": r"\bimplemented_by\b",
        "extern": r"@\[\s*extern\b",
        "unsafe": r"^\s*(?:@\[[^\]]*\]\s*)*(?:\w+\s+)*unsafe\s+(?:def|theorem|lemma|instance|opaque)\b",
        "debug.skipKernelTC": r"\bdebug\.skipKernelTC\b",
        "Lean.ofReduceBool": r"\bofReduceBool\b",
        "Lean.trustCompiler": r"\btrustCompiler\b",
    }
    return sorted(name for name, pattern in patterns.items() if re.search(pattern, code, re.M))
