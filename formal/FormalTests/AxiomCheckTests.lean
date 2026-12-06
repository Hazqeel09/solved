import FormalTests.AxiomCheck

/-!
# Regression tests for the axiom check

The check accepts a constructive theorem (no axioms) and a classical one (all three standard
axioms), and rejects any axiom outside the allowed list, naming exactly the offending axioms.
-/

namespace FormalTests.AxiomCheckTests

theorem constructive (p : Prop) (hp : p) : p := hp

theorem uses_propext_only (p q : Prop) (h : p ↔ q) : p = q := propext h

#assert_standard_axioms FormalTests.AxiomCheckTests.constructive
#assert_standard_axioms FormalTests.AxiomCheckTests.uses_propext_only
#assert_standard_axioms Classical.em

#assert_axioms_within [propext] FormalTests.AxiomCheckTests.uses_propext_only

/-- error: 'Classical.em' depends on axioms outside the allowed list: [Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms_within [propext] Classical.em

/-- error: 'FormalTests.AxiomCheckTests.uses_propext_only' depends on axioms outside the allowed list: [propext] -/
#guard_msgs in
#assert_axioms_within [Quot.sound] FormalTests.AxiomCheckTests.uses_propext_only

end FormalTests.AxiomCheckTests
