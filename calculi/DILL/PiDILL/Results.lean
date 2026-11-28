/-
The goals of `PiDILL/Statements.lean`, proved.  Theory file: it ends with
its bound on axioms.
-/
import PiDILL.Statements
import DILL.Soundness

namespace PiDILL

open DILL

/-- **G1a**: what is typable is valid, by erasure and DILL's soundness
(S3 of the Lean DILL). -/
theorem soundness : Soundness := fun j ⟨t⟩ => DILL.soundness j.seq ⟨t.erase⟩

end PiDILL

#axioms_within_file [propext, Quot.sound]
