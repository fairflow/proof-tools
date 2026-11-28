/-
**G8c**, structural congruence decided (brief 2-3): a function the
kernel runs, answering `true` exactly when two processes are structurally
congruent (CPT Def. 2.2, with `≡α`).

    scongB P Q := decT (db [] P) (db [] Q)
    cd_scongB_iff : scongB P Q = true ↔ P ≡ₛ Q

The two halves meet at `TC`, structural congruence of nameless processes:
`cd_scong_iff_tc` (`CongDB.lean`: `P ≡ₛ Q ↔ TC (db [] P) (db [] Q)`) and
`cd_decT_iff` (`CongNFSound.lean`: `decT D D' = true ↔ TC D D'`).

Theory file: it ends with its bound on axioms.
-/
import PiDILL.CongDB
import PiDILL.CongNF

namespace PiDILL

open Proc

/-- **The decision of `≡ₛ`**: the nameless forms put in normal form and
matched up to a permutation of each level's binders and threads. -/
def scongB (P Q : Proc) : Bool := CD.decT (CD.db [] P) (CD.db [] Q)

theorem cd_scongB_iff {P Q : Proc} : scongB P Q = true ↔ P ≡ₛ Q :=
  (CD.cd_decT_iff _ _).trans (cd_scong_iff_tc P Q).symm

/-- **G8c**. -/
def scongDecider : SCongDecider := ⟨scongB, fun _ _ => cd_scongB_iff⟩

/-- `≡ₛ` is decidable, by a function the kernel runs. -/
instance cd_decScong (P Q : Proc) : Decidable (P ≡ₛ Q) :=
  decidable_of_iff _ cd_scongB_iff

end PiDILL

#axioms_within_file [propext, Quot.sound]
