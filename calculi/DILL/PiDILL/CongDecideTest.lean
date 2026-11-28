/-
The screens of brief 2-3, each answered by the decision of G8c
(`scongB`, `CongDecide.lean`) in the kernel, `decide +kernel`; and, from
`cd_scongB_iff`, each as a statement about `≡ₛ`.  Names `x = 0`,
`y = 1`, `z = 2`, `a = 3`, `b = 4`.
-/
import PiDILL.CongDecide
import PiDILL.Source

namespace PiDILL.CongDecideTest

open PiDILL Proc Source

/-- `0 ∣ x⟨y⟩.0 ≡ x⟨y⟩.0` (S0, S∣C). -/
theorem screen1 : (.nil ∣ .out 0 1 .nil) ≡ₛ .out 0 1 .nil := by decide +kernel
/-- `(νx)(νy)x⟨y⟩.0 ≡ (νy)(νx)x⟨y⟩.0` (Sνν). -/
theorem screen2 : Proc.nu 0 (.nu 1 (.out 0 1 .nil)) ≡ₛ .nu 1 (.nu 0 (.out 0 1 .nil)) := by
  decide +kernel
/-- `(νx)x⟨y⟩.0 ≡ (νz)z⟨y⟩.0` (Sα). -/
theorem screen3 : Proc.nu 0 (.out 0 1 .nil) ≡ₛ .nu 2 (.out 2 1 .nil) := by decide +kernel
/-- `incompleteWitness ≡ (νb)(x⟨b⟩.0 ∣ x(z).a⟨a⟩.0)` (Sα then Sν∣). -/
theorem screen4 : incompleteWitness ≡ₛ .nu 4 (.out 0 4 .nil ∣ .inp 0 2 (.out 1 1 .nil)) := by
  decide +kernel
/-- `x(y).(νz)0 ≡ x(y).0` (Sν0 under a prefix). -/
theorem screen5 : Proc.inp 0 1 (.nu 2 .nil) ≡ₛ .inp 0 1 .nil := by decide +kernel
/-- `(νz)x⟨y⟩.0 ≡ x⟨y⟩.0` (an unused restriction). -/
theorem screen6 : Proc.nu 2 (.out 0 1 .nil) ≡ₛ .out 0 1 .nil := by decide +kernel
/-- `(νx)x(y).0 ∣ (νx)x(y).0 ≡ (νx)(νz)(x(y).0 ∣ z(y).0)` (two binders). -/
theorem screen7 : (Proc.nu 0 (.inp 0 1 .nil) ∣ .nu 0 (.inp 0 1 .nil)) ≡ₛ
    .nu 0 (.nu 2 (.inp 0 1 .nil ∣ .inp 2 1 .nil)) := by decide +kernel
/-- `(νx)x(y).0 ∣ (νx)x(y).0 ≢ (νx)(x(y).0 ∣ x(y).0)` (one binder against two). -/
theorem screen8 : ¬ (Proc.nu 0 (.inp 0 1 .nil) ∣ .nu 0 (.inp 0 1 .nil)) ≡ₛ
    .nu 0 (.inp 0 1 .nil ∣ .inp 0 1 .nil) := by decide +kernel
/-- `!x(y).0 ∣ !x(y).0 ≢ !x(y).0` (no replication law in Def. 2.2). -/
theorem screen9 : ¬ (Proc.rep 0 1 .nil ∣ .rep 0 1 .nil) ≡ₛ .rep 0 1 .nil := by decide +kernel
/-- `(νx)x⟨x⟩.0 ≢ x⟨x⟩.0` (a bound name is not a free one). -/
theorem screen10 : ¬ Proc.nu 0 (.out 0 0 .nil) ≡ₛ .out 0 0 .nil := by decide +kernel
/-- `x(y).y⟨y⟩.0 ≢ x(y).x⟨y⟩.0`. -/
theorem screen11 : ¬ Proc.inp 0 1 (.out 1 1 .nil) ≡ₛ .inp 0 1 (.out 0 1 .nil) := by decide +kernel
/-- `system`'s process against its S∣C (CPT §3.3.1). -/
theorem screen12 : Proc.nu s (SrvBody ∣ BClntBody) ≡ₛ .nu s (BClntBody ∣ SrvBody) := by
  decide +kernel
/-- `sharedOne`'s process against its S∣C (CPT §3.5.1). -/
theorem screen13 : Proc.nu c (Server ∣ BClient) ≡ₛ .nu c (BClient ∣ Server) := by decide +kernel

end PiDILL.CongDecideTest
