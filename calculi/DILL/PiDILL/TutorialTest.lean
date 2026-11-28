/-
Every output that `PiDILL/tutorial.md` quotes, and the solution of the
exercise it leaves to the reader, checked.  The sections are the page's.
Every message and every value was pasted from Lean's output after reading
it.

Code, not theory.  Names are the letters of `PiDILL.Letters`; the names
of the source are `s = a`, `tea = b`, `cc = c`, `r = d`, `pn = e`,
`cn = f`, `rc = g`, `c = h`, `pr = i`, `− = j`, `cof = k`.
-/
import PiDILL.Tactic
import PiDILL.Source
import PiDILL.Run
import PiDILL.Results

namespace PiDILL.TutorialTest

open ProofTools ProofTools.Explore DILL PiDILL PiDILL.Letters

/-! ## 1. The judgment -/

/-- The client's judgment of CPT p. 9, as the tactic shows it. -/
def clientJ : PJ := [] ⨾ [(a, Source.ServerProto)] ⊢ Source.BClntBody ∷ j ⦂ 𝟏

/-- The server's judgment. -/
def serverJ : PJ := [] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto

/-- info: ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0 :: j:1 -/
#guard_msgs in
#eval IO.println (judgStr clientJ)

/-- info: ·; · ⊢ a(e).a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊸ (1 ⊗ 1)) -/
#guard_msgs in
#eval IO.println (judgStr serverJ)

/-! ## 3. The server, a move at a time -/

/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove lolliR 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏))
---
info: pimove: at goal 0, 3 moves apply; no move is made. Try these:
  [apply] pimove oneL f
  [apply] pimove oneL e
  [apply] pimove equiv (Proc.nu g (Proc.out a g (Proc.par Proc.nil Proc.nil))) (SCc.nu g (SCc.out a g (SCc.trans (SCc.par_comm Proc.nil Proc.nil) (SCc.par_nil Proc.nil))))
---
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove equiv (Proc.nu g (Proc.out a g (Proc.par Proc.nil Proc.nil))) (SCc.nu g (SCc.out a g (SCc.trans (SCc.par_comm Proc.nil Proc.nil) (SCc.par_nil Proc.nil))))
---
info:   ·; · ⊢ a(e).a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊸ (1 ⊗ 1))   by T⊸R 1 ⊸ (1 ⊸ (1 ⊗ 1))
    ·; e:1 ⊢ a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊗ 1)   by T⊸R 1 ⊸ (1 ⊗ 1)
      ·; f:1, e:1 ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by T1L f:1
        ·; e:1 ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by T1L e:1
>         ? ·; · ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1
  at 0.0.0.0: open goal 0; 1 open in all
-/
#guard_msgs in
example : Att S true serverJ := by
  pimove
  pimove lolliR 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏))
  pimove lolliR 𝟏 (𝟏 ⊗ 𝟏)
  pimove
  pimove oneL f
  pimove oneL e
  pimove
  pimove where
  all_goals leave_open

/-- The certificate of `(νrc)s⟨rc⟩.(0 ∣ 0) ≡ (νrc)s⟨rc⟩.0`. -/
def rcCert : SCc := .nu g (.out a g (.par_nil .nil))

/-- `·; · ⊢ SrvBody_s :: s:ServerProto` (CPT p. 9). -/
def server : Der S serverJ := by
  pimove lolliR 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏))
  pimove lolliR 𝟏 (𝟏 ⊗ 𝟏)
  pimove oneL f
  pimove oneL e
  pimove equiv (.nu g (.out a g (.nil ∣ .nil))) rcCert
  pimove tensorR 𝟏 𝟏 []
  pimove oneR
  pimove oneR

/--
info: ·; · ⊢ a(e).a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊸ (1 ⊗ 1))   by T⊸R 1 ⊸ (1 ⊸ (1 ⊗ 1))
  ·; e:1 ⊢ a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊗ 1)   by T⊸R 1 ⊸ (1 ⊗ 1)
    ·; f:1, e:1 ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by T1L f:1
      ·; e:1 ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by T1L e:1
        ·; · ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by ≡ from (νg)a⟨g⟩.(0 ∣ 0)
          ·; · ⊢ (νg)a⟨g⟩.(0 ∣ 0) :: a:1 ⊗ 1   by T⊗R 1 ⊗ 1 []
            ·; · ⊢ 0 :: g:1   by T1R
            ·; · ⊢ 0 :: a:1   by T1R
-/
#guard_msgs in
#eval IO.println server.render

/-! ## 4. The client, and its first refusal -/

/--
error: the move does not apply to goal 0: T⊸L: the process is not (νy)x⟨y⟩.(P ∣ Q) on the move's name x
-/
#guard_msgs in
example : Att S true clientJ := by
  pimove lolliL a 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏)) []

/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove equiv (Proc.nu b (Proc.out a b (Proc.par Proc.nil (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))))) (SCc.nu b (SCc.out a b (SCc.trans (SCc.par_comm Proc.nil (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))) (SCc.par_nil (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))))))
-/
#guard_msgs in
example : Att S true clientJ := by
  pimove
  all_goals leave_open

/-- The certificate of `Source.client`: from the rules' process
`(νtea)s⟨tea⟩.(0 ∣ (νcc)s⟨cc⟩.(0 ∣ s(r).0))` to the source's. -/
def clientCert : SCc :=
  let T : Proc := .inp a d .nil
  let X : Proc := .nu c (.out a c (.nil ∣ T))
  .nu b (.out a b (.trans (.trans (.par_comm .nil X) (.par_nil X))
    (.nu c (.out a c (.trans (.par_comm .nil T) (.par_nil T))))))

/-- `·; s:ServerProto ⊢ BClntBody_s :: −:1` (CPT p. 9), the `≡` made once. -/
def client : Der S clientJ := by
  pimove equiv Source.BClntBodyRules clientCert
  pimove lolliL a 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏)) []
  pimove oneR
  pimove lolliL a 𝟏 (𝟏 ⊗ 𝟏) []
  pimove oneR
  pimove tensorL a 𝟏 𝟏
  pimove oneL d
  pimove oneL a
  pimove oneR

/--
info: ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0 :: j:1   by ≡ from (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.(0 ∣ a(d).0))
  ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.(0 ∣ a(d).0)) :: j:1   by T⊸L a:1 ⊸ (1 ⊸ (1 ⊗ 1)) []
    ·; · ⊢ 0 :: b:1   by T1R
    ·; a:1 ⊸ (1 ⊗ 1) ⊢ (νc)a⟨c⟩.(0 ∣ a(d).0) :: j:1   by T⊸L a:1 ⊸ (1 ⊗ 1) []
      ·; · ⊢ 0 :: c:1   by T1R
      ·; a:1 ⊗ 1 ⊢ a(d).0 :: j:1   by T⊗L a:1 ⊗ 1
        ·; d:1, a:1 ⊢ 0 :: j:1   by T1L d:1
          ·; a:1 ⊢ 0 :: j:1   by T1L a:1
            ·; · ⊢ 0 :: j:1   by T1R
-/
#guard_msgs in
#eval IO.println client.render

/-! ## 5. Certificates of `≡` -/

/-- What a certificate proves, in the source's notation. -/
def proves (c : SCc) : String :=
  match c.check with
  | some (P, Q) => procStr P false ++ "  ≡  " ++ procStr Q false
  | none => "nothing"

/-- info: (νg)a⟨g⟩.(0 ∣ 0)  ≡  (νg)a⟨g⟩.0 -/
#guard_msgs in
#eval IO.println (proves rcCert)

/-- info: (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.(0 ∣ a(d).0))  ≡  (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0 -/
#guard_msgs in
#eval IO.println (proves clientCert)

-- Sν∣ where the name is free on the left: refused
/-- info: nothing -/
#guard_msgs in
#eval IO.println (proves (.nu_par a (.out a b .nil) .nil))

example : rcCert.check = some (.nu g (.out a g (.nil ∣ .nil)), .nu g (.out a g .nil)) := by
  decide +kernel

/-! ## 6. Refusals -/

/-- error: pimove: no move applies at goal 0 -/
#guard_msgs in
example : Att S true ([] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏) := by
  pimove

/--
error: the move does not apply to goal 0: T⊗R: the zone named for the first premise is not part of the linear zone
-/
#guard_msgs in
example : Att S true ([] ⨾ [(e, 𝟏)] ⊢ .nu g (.out a g (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊗ 𝟏) := by
  pimove tensorR 𝟏 𝟏 [(f, 𝟏)]

/-- error: the move does not apply to goal 0: T⊗R: the name sent is not fresh -/
#guard_msgs in
example : Att S true ([] ⨾ [(e, 𝟏)] ⊢ .nu e (.out a e (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊗ 𝟏) := by
  pimove tensorR 𝟏 𝟏 []

/-- error: the move does not apply to goal 0: T1R: the names of the judgment are not distinct -/
#guard_msgs in
example : Att S true ([(a, 𝟏)] ⨾ [] ⊢ .nil ∷ a ⦂ 𝟏) := by
  pimove oneR

/-! ## 7. The cut, and a walk -/

/-- `·; · ⊢ (νs)(SrvBody_s ∣ BClntBody_s) :: −:1` (CPT p. 9). -/
def system : Der S ([] ⨾ [] ⊢ .nu a (Source.SrvBody ∣ Source.BClntBody) ∷ j ⦂ 𝟏) := by
  pimove cut Source.ServerProto []
  · exact server
  · exact client

set_option walk.offer false in
/--
info: > ·; · ⊢ (νa)(a(e).a(f).(νg)a⟨g⟩.0 ∣ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0) :: j:1   by Tcut (1 ⊸ (1 ⊸ (1 ⊗ 1))) []
    0: ·; · ⊢ a(e).a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊸ (1 ⊗ 1))   by T⊸R 1 ⊸ (1 ⊸ (1 ⊗ 1))   [closed]
    1: ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0 :: j:1   by ≡ from (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.(0 ∣ a(d).0))   [closed]
  at the root: 2 premises; no open goals
-/
#guard_msgs in
#walk system

/--
info:   ·; · ⊢ (νa)(a(e).a(f).(νg)a⟨g⟩.0 ∣ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0) :: j:1   by Tcut (1 ⊸ (1 ⊸ (1 ⊗ 1))) []
>   ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0 :: j:1   by ≡ from (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.(0 ∣ a(d).0))
      0: ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.(0 ∣ a(d).0)) :: j:1   by T⊸L a:1 ⊸ (1 ⊸ (1 ⊗ 1)) []   [closed]
  at 1: 1 premise; no open goals
---
info: Motions from here:
  [apply] down 0
  [apply] up
  [apply] left
  [apply] top
-/
#guard_msgs in
#walk system down 1

/-! ## 8. Out of the explorer: the typing, and its erasure to DILL -/

example : famOfDer server = Source.server := rfl
example : famOfDer client = Source.client := rfl
example : famOfDer system = Source.system := rfl

/-- The rules of a DILL derivation, from the last one up. -/
def sketch {c : Bool} : {j : Seq} → Fam c j → String
  | _, .init _ _ => "init"
  | _, .copy _ _ d => "copy(" ++ sketch d ++ ")"
  | _, .tensorL _ _ _ _ d => "⊗L(" ++ sketch d ++ ")"
  | _, .tensorR _ _ _ d₁ d₂ => "⊗R(" ++ sketch d₁ ++ ", " ++ sketch d₂ ++ ")"
  | _, .oneL _ _ d => "1L(" ++ sketch d ++ ")"
  | _, .oneR _ => "1R"
  | _, .lolliL _ _ _ _ _ d₁ d₂ => "⊸L(" ++ sketch d₁ ++ ", " ++ sketch d₂ ++ ")"
  | _, .lolliR d => "⊸R(" ++ sketch d ++ ")"
  | _, .withL₁ _ _ _ _ d => "&L₁(" ++ sketch d ++ ")"
  | _, .withL₂ _ _ _ _ d => "&L₂(" ++ sketch d ++ ")"
  | _, .withR d₁ d₂ => "&R(" ++ sketch d₁ ++ ", " ++ sketch d₂ ++ ")"
  | _, .topR => "⊤R"
  | _, .zeroL _ _ => "0L"
  | _, .plusL _ _ _ _ d₁ d₂ => "⊕L(" ++ sketch d₁ ++ ", " ++ sketch d₂ ++ ")"
  | _, .plusR₁ d => "⊕R₁(" ++ sketch d ++ ")"
  | _, .plusR₂ d => "⊕R₂(" ++ sketch d ++ ")"
  | _, .bangL _ _ _ d => "!L(" ++ sketch d ++ ")"
  | _, .bangR _ d => "!R(" ++ sketch d ++ ")"
  | _, .cut _ _ _ _ _ d₁ d₂ => "cut(" ++ sketch d₁ ++ ", " ++ sketch d₂ ++ ")"
  | _, .cutU _ _ d₁ d₂ => "cut!(" ++ sketch d₁ ++ ", " ++ sketch d₂ ++ ")"

/-- A DILL sequent, in the source's notation. -/
def seqStr (s : Seq) : String :=
  let z (Γ : List Form) := if Γ.isEmpty then "·" else ", ".intercalate (Γ.map (formStr · false))
  z s.unr ++ " ; " ++ z s.lin ++ " ⟹ " ++ formStr s.goal false

/-- info: · ; · ⟹ 1 ⊸ (1 ⊸ (1 ⊗ 1)) -/
#guard_msgs in
#eval IO.println (seqStr serverJ.seq)

/-- info: · ; 1 ⊸ (1 ⊸ (1 ⊗ 1)) ⟹ 1 -/
#guard_msgs in
#eval IO.println (seqStr clientJ.seq)

/-- info: cut(⊸R(⊸R(1L(1L(⊗R(1R, 1R))))), ⊸L(1R, ⊸L(1R, ⊗L(1L(1L(1R)))))) -/
#guard_msgs in
#eval IO.println (sketch (famOfDer system).erase)

/-- info: 7 -/
#guard_msgs in
#eval (famOfDer system).erase.height

/-! ## 9. Running the system -/

/-- The system of CPT p. 9. -/
def sysP : Proc := .nu a (Source.SrvBody ∣ Source.BClntBody)

/--
info: (νa)(a(e).a(f).(νg)a⟨g⟩.0 ∣ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0)
(νa)(νb)((νc)a⟨c⟩.a(d).0 ∣ (a(f).(νg)a⟨g⟩.0 ∣ 0))
(νa)(νb)(νc)(a(d).0 ∣ ((νg)a⟨g⟩.0 ∣ 0))
(νa)(νb)(νc)(νg)(0 ∣ (0 ∣ 0))
-/
#guard_msgs in
#eval IO.println ("\n".intercalate ((run 10 sysP).map (procStr · false)))

example : (run 10 sysP).length = 4 := by decide +kernel

/-- The first step of the run, a reduction by `reducts_sound`. -/
theorem sys_first_step :
    sysP ⟶ .nu a (.nu b (.nu c (.out a c (.inp a d .nil)) ∣
      (.inp a f (.nu g (.out a g .nil)) ∣ .nil))) :=
  reducts_sound (by decide +kernel)

/-- info: (νb)a⟨b⟩.0 ∣ a(c).b⟨b⟩.0 -/
#guard_msgs in
#eval IO.println (procStr incompleteWitness false)

example : reducts incompleteWitness = [] := by decide +kernel

/-! ## 10. The exercise left to the reader: `QClntBody` (CPT p. 12) -/

/-- `ServerProto2 ≜ (N ⊸ I ⊸ (N ⊗ 1)) & (N ⊸ (I ⊗ 1))` (p. 11). -/
def ServerProto2 : Form := (𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) & (𝟏 ⊸ (𝟏 ⊗ 𝟏))

/-- `QClntBody_s ≜ s.inr; (νcof)s⟨cof⟩.s(pr).0` (p. 12). -/
def QClntBody : Proc := .inr a (.nu k (.out a k (.inp a i .nil)))

/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove withL₂ a (𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) (𝟏 ⊸ (𝟏 ⊗ 𝟏))
-/
#guard_msgs in
example : Att S true ([] ⨾ [(a, ServerProto2)] ⊢ QClntBody ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

/-- The solution. -/
def qclient : Der S ([] ⨾ [(a, ServerProto2)] ⊢ QClntBody ∷ j ⦂ 𝟏) := by
  pimove withL₂ a (𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) (𝟏 ⊸ (𝟏 ⊗ 𝟏))
  pimove equiv (Proc.nu k (Proc.out a k (Proc.par Proc.nil (Proc.inp a i Proc.nil))))
    (SCc.nu k (SCc.out a k (SCc.trans (SCc.par_comm Proc.nil (Proc.inp a i Proc.nil))
      (SCc.par_nil (Proc.inp a i Proc.nil)))))
  pimove lolliL a 𝟏 (𝟏 ⊗ 𝟏) []
  pimove oneR
  pimove tensorL a 𝟏 𝟏
  pimove oneL i
  pimove oneL a
  pimove oneR

/--
info: ·; a:(1 ⊸ (1 ⊸ (1 ⊗ 1))) & (1 ⊸ (1 ⊗ 1)) ⊢ a.inr; (νk)a⟨k⟩.a(i).0 :: j:1   by T&L2 a:(1 ⊸ (1 ⊸ (1 ⊗ 1))) & (1 ⊸ (1 ⊗ 1))
  ·; a:1 ⊸ (1 ⊗ 1) ⊢ (νk)a⟨k⟩.a(i).0 :: j:1   by ≡ from (νk)a⟨k⟩.(0 ∣ a(i).0)
    ·; a:1 ⊸ (1 ⊗ 1) ⊢ (νk)a⟨k⟩.(0 ∣ a(i).0) :: j:1   by T⊸L a:1 ⊸ (1 ⊗ 1) []
      ·; · ⊢ 0 :: k:1   by T1R
      ·; a:1 ⊗ 1 ⊢ a(i).0 :: j:1   by T⊗L a:1 ⊗ 1
        ·; i:1, a:1 ⊢ 0 :: j:1   by T1L i:1
          ·; a:1 ⊢ 0 :: j:1   by T1L a:1
            ·; · ⊢ 0 :: j:1   by T1R
-/
#guard_msgs in
#eval IO.println qclient.render

end PiDILL.TutorialTest
