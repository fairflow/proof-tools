/-
G4 at work on the source's `system` (`PiDILL/Source.lean`, CPT §3.3.1):
it is live, so `progress` (`PiDILL/Progress.lean`) gives it a reduction.
Brief 2-3.  It ends with its bound on axioms.
-/
import PiDILL.Progress
import PiDILL.Source

namespace PiDILL.ProgressExamples

open DILL Proc Source

/-- `(νs)(SrvBody ∣ BClntBody)` is live: the server's input is a guard. -/
theorem system_live : Live (.nu s (SrvBody ∣ BClntBody)) :=
  ⟨[s], SrvBody, BClntBody, rfl, .refl _⟩

/-- `system` reduces, by G4. -/
theorem system_progress : ∃ Q, Proc.nu s (SrvBody ∣ BClntBody) ⟶ Q :=
  progress _ _ ⟨system⟩ system_live

end PiDILL.ProgressExamples

#axioms_within_file [propext, Quot.sound]
