import ProofTools.Audit
import LeanCertifyTest.AxiomWalkA

/-!
# The audit commands read the library's axiom walk, not core's collector

`S9` (imported from `LeanCertifyTest/AxiomWalkA.lean`) depends on
`Classical.choice`. Core's collector reports that a theorem whose statement
mentions it depends on no axiom (lean4 issue 15226;
`LeanCertifyTest/AxiomWalk.lean` pins that). A bound read from core's
collector would pass here. These fail, as they must.
-/

theorem usesS9' (_ : S9) : True := trivial

/-- info: 'usesS9'' does not depend on any axioms -/
#guard_msgs in
#print axioms usesS9'

/--
error: 'usesS9'' depends on Classical.choice, which the bound does not allow.
  declared: [propext, Quot.sound]
Locate the entry with:  #axiom_path Classical.choice usesS9'
-/
#guard_msgs in
#axioms_within usesS9' [propext, Quot.sound]

/-- info: #axioms_within usesS9' [Classical.choice] -/
#guard_msgs in
#axioms_within_pin usesS9'

#guard_msgs in
#axioms_within usesS9' [Classical.choice]
