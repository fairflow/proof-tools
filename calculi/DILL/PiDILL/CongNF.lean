/-
G8c, Part T (brief 2-3): structural congruence of nameless processes
(`TC`, `CongT.lean`) decided by a function the kernel runs,

    cd_decT_iff : decT D D' = true ↔ TC D D'

`decT` (`CongNFDefs.lean`) puts both processes in normal form (`nf`:
restrictions pulled out to the top of each level, `0` and unused
restrictions dropped, parallel compositions flattened) and matches the
normal forms up to a permutation of each level's binders and of its
threads, by an exhaustive search (`permsK`, `picks`).  Structural
recursion only.

* `CongNFBasic.lean`: renamings, used indices, `F2`, `permsK` = the
  bijections of `0, …, k-1`;
* `CongNFMatch.lean`: the matching characterised (`LvRel`); reflexive,
  symmetric, transitive, compatible with renamings, carries used indices;
* `CongNFNorm.lean`: the complete half, `TC D D' → decT D D' = true`;
* `CongNFSound.lean`: the sound half, and `cd_decT_iff`.

Theory file: it ends with its bound on axioms.
-/
import PiDILL.CongNFSound

namespace PiDILL.CD

open Proc

/-! ## The kernel runs it (names `x = 0`, `y = 1`, `z = 2`) -/

theorem cd_decT_screen1 : decT (db [] (.nil ∣ .out 0 1 .nil)) (db [] (.out 0 1 .nil)) = true := by decide +kernel
theorem cd_decT_screen2 : decT (db [] (.nu 0 (.nu 1 (.out 0 1 .nil)))) (db [] (.nu 1 (.nu 0 (.out 0 1 .nil)))) = true := by
  decide +kernel
theorem cd_decT_screen3 : decT (db [] (.nu 0 (.inp 0 1 .nil) ∣ .nu 0 (.inp 0 1 .nil)))
    (db [] (.nu 0 (.nu 2 (.inp 0 1 .nil ∣ .inp 2 1 .nil)))) = true := by decide +kernel
theorem cd_decT_screen4 : decT (db [] (.nu 0 (.inp 0 1 .nil) ∣ .nu 0 (.inp 0 1 .nil)))
    (db [] (.nu 0 (.inp 0 1 .nil ∣ .inp 0 1 .nil))) = false := by decide +kernel
theorem cd_decT_screen5 : decT (db [] (.rep 0 1 .nil ∣ .rep 0 1 .nil)) (db [] (.rep 0 1 .nil)) = false := by
  decide +kernel

end PiDILL.CD

#axioms_within_file [propext, Quot.sound]
