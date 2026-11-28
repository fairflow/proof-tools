/-
R3 without its hypothesis: with G3 PROVED (`PiDILL/Continuation.lean`),
every process of a run from a typed process is typed at the same
judgment.  Theory file: it ends with its bound on axioms.
-/
import PiDILL.Run
import PiDILL.Continuation
import PiDILL.Source

namespace PiDILL

open DILL

/-- **A run stays typed.** -/
theorem typedRun {Γ Δ : List Hyp} {P : Proc} {z : Name} {C : Form}
    (t : Nonempty (Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C))) (n : Nat) :
    ∀ Q ∈ run n P, Nonempty (Typ (Γ ⨾ Δ ⊢ Q ∷ z ⦂ C)) :=
  run_typed subjectReduction t n

/-- Every process of the run of the system of CPT p. 9 is typed at
`·; · ⊢ − :: −:1`. -/
theorem system_run_typed :
    ∀ Q ∈ run 10 (.nu Source.s (Source.SrvBody ∣ Source.BClntBody)),
      Nonempty (Typ ([] ⨾ [] ⊢ Q ∷ Source.anon ⦂ 𝟏)) :=
  typedRun ⟨Source.system⟩ 10

end PiDILL

#axioms_within_file [propext, Quot.sound]
