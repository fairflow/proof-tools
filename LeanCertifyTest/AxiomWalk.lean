import LeanCertify
import LeanCertifyTest.AxiomWalkA

/-!
# The library's axiom walk against core's collector (R9 for the pin itself)

`S9` is imported from `LeanCertifyTest/AxiomWalkA.lean`, where
`#print axioms S9` reports `Classical.choice`. Here core's collector reports
that `S9`, and a theorem whose statement mentions it, depend on no axiom
(lean4 issue 15226). `Certify.axiomsOf` reports the axiom on all three, and
the pin `#certify_axioms` rejects the theorem.

The first block pins the fault of core on this toolchain. When it stops
passing, core has been repaired: replace it by the corrected output and keep
the rest.
-/

open Lean

theorem usesS9 (_ : S9) : True := trivial

/-- info: 'S9' does not depend on any axioms -/
#guard_msgs in
#print axioms S9

/-- info: 'S9.mk' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms S9.mk

/-- info: 'usesS9' does not depend on any axioms -/
#guard_msgs in
#print axioms usesS9

/-- info: #[#[`Classical.choice], #[`Classical.choice], #[`Classical.choice]] -/
#guard_msgs in
#eval show CoreM _ from do
  return #[← Certify.axiomsOf ``S9, ← Certify.axiomsOf ``S9.mk, ← Certify.axiomsOf ``usesS9]

-- The walk again, now from the kept table: the same answers.
/-- info: #[#[`Classical.choice], #[`Classical.choice]] -/
#guard_msgs in
#eval show CoreM _ from do
  return #[← Certify.axiomsOf ``usesS9, ← Certify.axiomsOf ``S9]

-- A constructor carries the axioms of its whole block; a constant with none has none.
/-- info: #[#[], #[], #[`propext, `Classical.choice, `Quot.sound]] -/
#guard_msgs in
#eval show CoreM _ from do
  return #[← Certify.axiomsOf ``Nat.succ, ← Certify.axiomsOf ``Nat.add_comm,
    ← Certify.axiomsOf ``Classical.em]

/--
error: R4 fails: usesS9 depends on [Classical.choice], outside the allow-list [propext, Quot.sound]
-/
#guard_msgs in
#certify_axioms usesS9
