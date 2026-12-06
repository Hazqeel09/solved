import Lean

/-!
# Axiom check for the generated audit

`#assert_standard_axioms c` fails unless every axiom that the constant `c` depends on is one of
`propext`, `Classical.choice` and `Quot.sound`. A theorem may use fewer of them (a constructive
proof uses none); it may not depend on `sorryAx`, on `Lean.ofReduceBool` or `Lean.trustCompiler`
(from `native_decide`), or on any project axiom.

`#print axioms` with `#guard_msgs` would instead require one exact axiom list per theorem, which
the audit generator cannot know without elaborating the proof.
-/

namespace FormalTests.AxiomCheck

open Lean Elab Command

/-- The axioms a cited theorem may depend on. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Fail unless every axiom that `c` depends on is in `allowed`; the offending axioms are listed
in alphabetical order. -/
def checkAxioms (c : Name) (allowed : List Name) : CommandElabM Unit := do
  let used ← liftCoreM <| collectAxioms c
  let extra := (used.toList.filter (· ∉ allowed)).map toString |>.toArray.qsort (· < ·)
  unless extra.isEmpty do
    throwError "'{c}' depends on axioms outside the allowed list: {extra.toList}"

/-- `#assert_standard_axioms c`: `c` depends on no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`. -/
elab "#assert_standard_axioms " id:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  checkAxioms c standardAxioms

/-- `#assert_axioms_within [a, …] c`: `c` depends on no axiom outside the given list. Used to test
the check itself with a narrower list. -/
elab "#assert_axioms_within " "[" allowed:ident,* "] " id:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let names ← allowed.getElems.toList.mapM fun a =>
    liftCoreM <| realizeGlobalConstNoOverloadWithInfo a.raw
  checkAxioms c names

end FormalTests.AxiomCheck
