/-
Tests of G8a, G8b and the `scong` tactic (brief 2-3, amended): the lints
of lean-certify on both certifiers (R2, R3), one corrupted certificate
refused by each gate (R9), the reasons of G8b pinned (what the cheap
invariants refute, what they leave flagged), and the tactic on two of the
congruences written by hand in `Source.lean` and `SRExamples.lean`.
-/
import PiDILL.SCTactic
import PiDILL.Source
import LeanCertify

namespace PiDILL.SCTest

open PiDILL Proc Source SCP

/-! ## The statements (R10) -/

/-- info: PiDILL.SCongHolds (s : SCongSpec) : Prop -/
#guard_msgs in #check SCongHolds
/-- info: PiDILL.scongCertifier : SCongCertifier -/
#guard_msgs in #check scongCertifier
/-- info: PiDILL.scongRefuter : SCongRefuter SCr -/
#guard_msgs in #check scongRefuter

/-! ## The lints (R2, R3) -/

/-- info: R3 passes: the evaluation path of scongCertifier is structural -/
#guard_msgs in #certify_structural scongCertifier
/-- info: R2 passes: the property of scongCertifier mentions no budget -/
#guard_msgs in #certify_statement scongCertifier
/-- info: R3 passes: the evaluation path of scongRefuter is structural -/
#guard_msgs in #certify_structural scongRefuter
/-- info: R2 passes: the property of scongRefuter mentions no budget -/
#guard_msgs in #certify_statement scongRefuter

/-! ## Negative tests (R9) -/

/-- A corrupted certificate: `S∣C` where `S0` is needed. -/
example : scongCertifier.check (.nil ∣ .out 0 1 .nil, .out 0 1 .nil)
    (.par_comm .nil (.out 0 1 .nil)) = false := by decide +kernel

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  scongCertifier.check (nil ∣ out 0 1 nil, out 0 1 nil) (SCc.par_comm nil (out 0 1 nil)) = true
is false
-/
#guard_msgs in
example : SCongHolds (.nil ∣ .out 0 1 .nil, .out 0 1 .nil) :=
  scongCertifier.verdict _ (.par_comm .nil (.out 0 1 .nil))

/-- A wrong refutation: the two sides are congruent. -/
example : scongRefuter.check (.nil ∣ .out 0 1 .nil, .out 0 1 .nil) .nf = false := by decide +kernel

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  scongRefuter.check (nil ∣ out 0 1 nil, out 0 1 nil) SCr.nf = true
is false
-/
#guard_msgs in
example : ¬ SCongHolds (.nil ∣ .out 0 1 .nil, .out 0 1 .nil) := scongRefuter.verdict _ .nf

/-! ## G8b: what the cheap invariants settle (free names, counts of
prefixes by kind and depth), each pinned by the kernel -/

/-- `!x(y).0 ∣ !x(y).0 ≢ !x(y).0`: two replicated inputs at depth 0 against one. -/
example : ¬ SCongHolds (.rep 0 1 .nil ∣ .rep 0 1 .nil, .rep 0 1 .nil) := scongRefuter.verdict _ (.count 2 0)
example : cheap (.rep 0 1 .nil ∣ .rep 0 1 .nil) (.rep 0 1 .nil) = some (.count 2 0) := by decide +kernel
/-- `(νx)x⟨x⟩.0 ≢ x⟨x⟩.0`: `x` free on the right only. -/
example : ¬ SCongHolds (.nu 0 (.out 0 0 .nil), .out 0 0 .nil) := scongRefuter.verdict _ (.fn 0)
example : cheap (.nu 0 (.out 0 0 .nil)) (.out 0 0 .nil) = some (.fn 0) := by decide +kernel
/-- `x(y).0 ≢ x(y).0 ∣ x(y).0`, and `x⟨y⟩.x(z).0 ≢ x⟨y⟩.0 ∣ x(z).0`: counts. -/
example : cheap (.inp 0 1 .nil) (.inp 0 1 .nil ∣ .inp 0 1 .nil) = some (.count 1 0) := by decide +kernel
example : cheap (.out 0 1 (.inp 0 2 .nil)) (.out 0 1 .nil ∣ .inp 0 2 .nil) = some (.count 1 0) := by
  decide +kernel

/-! ## G8b: what the cheap invariants leave flagged (and the third
reason, G8c's decision, refutes) -/

/-- `(νx)x(y).0 ∣ (νx)x(y).0` against `(νx)(x(y).0 ∣ x(y).0)`: one binder against two. -/
example : cheap (.nu 0 (.inp 0 1 .nil) ∣ .nu 0 (.inp 0 1 .nil)) (.nu 0 (.inp 0 1 .nil ∣ .inp 0 1 .nil))
    = none := by decide +kernel
example : ¬ SCongHolds (.nu 0 (.inp 0 1 .nil) ∣ .nu 0 (.inp 0 1 .nil), .nu 0 (.inp 0 1 .nil ∣ .inp 0 1 .nil)) :=
  scongRefuter.verdict _ .nf
/-- `x(y).y⟨y⟩.0` against `x(y).x⟨y⟩.0`: the subject of the output. -/
example : cheap (.inp 0 1 (.out 1 1 .nil)) (.inp 0 1 (.out 0 1 .nil)) = none := by decide +kernel
example : ¬ SCongHolds (.inp 0 1 (.out 1 1 .nil), .inp 0 1 (.out 0 1 .nil)) := scongRefuter.verdict _ .nf
/-- `x⟨y⟩.z⟨y⟩.0 ∣ z⟨y⟩.0` against `z⟨y⟩.x⟨y⟩.0 ∣ x⟨y⟩.0`: the same free
names and the same counts; the subjects differ in order. -/
example : cheap (.out 0 1 (.out 2 1 .nil) ∣ .out 2 1 .nil) (.out 2 1 (.out 0 1 .nil) ∣ .out 0 1 .nil)
    = none := by decide +kernel
example : ¬ SCongHolds (.out 0 1 (.out 2 1 .nil) ∣ .out 2 1 .nil, .out 2 1 (.out 0 1 .nil) ∣ .out 0 1 .nil) :=
  scongRefuter.verdict _ .nf

/-! ## `scong`, on two congruences written by hand -/

/-- `Source.client`'s `≡` (CPT p. 9), written there as
`.nu tea (.out s tea (SCong.trans (SCong.trans (.par_comm _ _) (.par_nil _)) …))`. -/
example : BClntBodyRules ≡ₛ BClntBody := by scong

/-- `SRExamples.system_red`'s `≡`, written there as
`.trans (.nu_par tea _ _ (by decide)) (.nu tea (.par_comm _ _))`. -/
example : (SrvBody ∣ BClntBody) ≡ₛ .nu tea (.out s tea (.nu cc (.out s cc (.inp s r .nil))) ∣ SrvBody) := by
  scong

-- `scong` refuses what is not congruent.
/-- error: scong: not structurally congruent, the producer refutes it: PiDILL.SCr.count 2 0 -/
#guard_msgs in
example : (.rep 0 1 .nil ∣ .rep 0 1 .nil) ≡ₛ .rep 0 1 .nil := by scong

end PiDILL.SCTest
