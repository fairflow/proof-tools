/-
G3 at work on the source's worked typings (`PiDILL/Source.lean`): a
reduction of `system` (§3.3.1) and one of `sharedOne` (§3.5.1), each
proved a reduction by the rules of `Red`, and each reduct given its
typing by `subjectReduction` (`PiDILL/Continuation.lean`).  Brief 2-2.
It ends with its bound on axioms.
-/
import PiDILL.Continuation
import PiDILL.Source

namespace PiDILL.SRExamples

open DILL Proc Source

/-! ## `system`: the client sends `tea` to the server (RC) -/

/-- The reduct: the server has received `tea` (for `pn`, which its body
does not use), the client continues with its second output. -/
def systemReduct : Proc :=
  .nu s (.nu tea (.nu cc (.out s cc (.inp s r .nil)) ∣ .inp s cn (.nu rc (.out s rc .nil))))

/-- `(νs)(SrvBody ∣ BClntBody) → systemReduct`: `tea` is extruded over the
server (Sν∣), the two sides exchanged (S∣C), then RC under `ν`. -/
theorem system_red : Proc.nu s (SrvBody ∣ BClntBody) ⟶ systemReduct :=
  .nu s (.cong (.trans (.nu_par tea _ _ (by decide)) (.nu tea (.par_comm _ _)))
    (.nu tea (.comm s tea pn _ _ (by decide))) (.refl _))

/-- The reduct of `system` is typed as `system` is: `·; · ⊢ systemReduct :: −:1`. -/
theorem system_reduct_typed : Nonempty (Typ ([] ⨾ [] ⊢ systemReduct ∷ anon ⦂ 𝟏)) :=
  subjectReduction _ _ _ _ _ _ ⟨system⟩ system_red

/-! ## `sharedOne`: the client asks the replicated server for a copy (R!) -/

/-- The reduct: a fresh copy of the server body on `s`, beside the client
body and the replicated server. -/
def sharedOneReduct : Proc :=
  .nu c (.nu s (BClntBody ∣ (SrvBody ∣ Server)))

/-- `(νc)(Server ∣ BClient) → sharedOneReduct`: `s` is extruded over the
server (Sν∣), the sides exchanged (S∣C), then R! under `ν`; the copy's
`SrvBody{s/s}` is `SrvBody`. -/
theorem sharedOne_red : Proc.nu c (Server ∣ BClient) ⟶ sharedOneReduct :=
  .nu c (.cong (.trans (.nu_par s _ _ (by decide)) (.nu s (.par_comm _ _)))
    (.nu s (.repl c s s _ _ (by decide))) (.refl _))

/-- The reduct of `sharedOne` is typed as `sharedOne` is. -/
theorem sharedOne_reduct_typed : Nonempty (Typ ([] ⨾ [] ⊢ sharedOneReduct ∷ anon ⦂ 𝟏)) :=
  subjectReduction _ _ _ _ _ _ ⟨sharedOne⟩ sharedOne_red

end PiDILL.SRExamples

#axioms_within_file [propext, Quot.sound]
