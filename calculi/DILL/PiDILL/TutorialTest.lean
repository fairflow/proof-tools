/-
Every output that `PiDILL/tutorial.md` quotes, and the solution of the
exercise it leaves to the reader, checked.  The sections are the page's.
Every message and every value was pasted from Lean's output after reading
it.  The solutions of the graded exercises of `Play/PiDILL.lean` are in
section 21.

Code, not theory.  Names are the letters of `PiDILL.Letters`; the names
of the source are `s = a`, `tea = b`, `cc = c`, `r = d`, `pn = e`,
`cn = f`, `rc = g`, `c = h`, `pr = i`, `− = j`, `cof = k`.
-/
import PiDILL.Tactic
import PiDILL.Source
import PiDILL.Run
import PiDILL.Results
import PiDILL.TypedRun
import PiDILL.Progress
import PiDILL.CongDecide
import PiDILL.SCTactic
import PiDILL.TwoBuyerTest

namespace PiDILL.TutorialTest

open ProofTools ProofTools.Explore DILL PiDILL PiDILL.Letters

/-! ## 1. The π-calculus: one reduction -/

/-- `a⟨b⟩.0 ∣ a(c).c⟨d⟩.0`: send `b` on `a`, and a receiver that then
sends on what it received. -/
def piEx : Proc := .out a b .nil ∣ .inp a c (.out c d .nil)

/-- info: a⟨b⟩.0 ∣ a(c).c⟨d⟩.0 -/
#guard_msgs in
#eval IO.println (procStr piEx false)

/-- info: 0 ∣ (b⟨d⟩.0 ∣ 0) -/
#guard_msgs in
#eval IO.println ("\n".intercalate ((reducts piEx).map (procStr · false)))

example : piEx ⟶ (.nil ∣ (.out b d .nil ∣ .nil)) := reducts_sound (by decide +kernel)

/-! ## 5. Structural congruence, matching up to renaming -/

-- `(νb)a⟨b⟩.0` and `(νc)a⟨c⟩.0` differ only in the name of a binder
/-- info: true -/
#guard_msgs in
#eval scongB (.nu b (.out a b .nil)) (.nu c (.out a c .nil))

-- `a(b).b⟨b⟩.0` and `a(b).a⟨b⟩.0` do not: the subject is bound in one only
/-- info: false -/
#guard_msgs in
#eval scongB (.inp a b (.out b b .nil)) (.inp a b (.out a b .nil))

/-! ## 9. Deciding `≡`: the decider, a certificate, the tactic -/

/-- Scope extrusion and commutation: `(νb)(a⟨b⟩.0 ∣ c(d).0) ≡ c(d).0 ∣ (νe)a⟨e⟩.0`. -/
def extrL : Proc := .nu b (.out a b .nil ∣ .inp c d .nil)
def extrR : Proc := .inp c d .nil ∣ .nu e (.out a e .nil)

/-- info: true -/
#guard_msgs in
#eval scongB extrL extrR

-- by the proved decider, run in the kernel
example : extrL ≡ₛ extrR := by decide +kernel

-- by the tactic: the compiled producer finds a certificate, the kernel checks it
example : extrL ≡ₛ extrR := by scong

-- the client's `≡` of section 14, found rather than written
example : Source.BClntBodyRules ≡ₛ Source.BClntBody := by scong

-- not congruent: the decider in the kernel proves the negation
example : ¬ (Proc.inp a b (.out b b .nil) ≡ₛ .inp a b (.out a b .nil)) := by decide +kernel

/-- error: scong: not structurally congruent, the producer refutes it: PiDILL.SCr.nf -/
#guard_msgs in
example : (Proc.inp a b (.out b b .nil)) ≡ₛ .inp a b (.out a b .nil) := by scong

/-! ## 11. The judgment, in Lean -/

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

/-! ## 13. The server, a move at a time -/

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

/-! ## 14. The client, and its first refusal -/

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

/-! ## 15. Certificates of `≡` -/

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

/-! ## 16. Refusals -/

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

/-! ## 17. The cut, and a walk -/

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

/-! ## 18. Out of the explorer: the typing, and its erasure to DILL -/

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

/-! ## 19. Running the system -/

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

/-- Every process of the run is typed, at the system's judgment (G3). -/
example : ∀ Q ∈ run 10 sysP, Nonempty (Typ ([] ⨾ [] ⊢ Q ∷ j ⦂ 𝟏)) :=
  typedRun ⟨famOfDer system⟩ 10

/-! ## 20. The Two-Buyer protocol (G9)

The parties and the runs, printed with the protocol's names by
`TwoBuyerTest.procText` (`s` is Seller's channel `sl`). -/

/-- info: s(t2).(νq1)s⟨q1⟩.(νr1)s⟨r1⟩.s.case(s(a2).(νd1)s⟨d1⟩.0, 0) -/
#guard_msgs in
#eval IO.println (TwoBuyerTest.procText TwoBuyer.Seller)

/-- info: (νt1)b1⟨t1⟩.b1(q2).b1.inl; 0 -/
#guard_msgs in
#eval IO.println (TwoBuyerTest.procText (TwoBuyer.Buyer1 true))

/-- info: b2(r2).b2.case(b2.inl; (νa1)b2⟨a1⟩.b2(d2).0, b2.inr; 0) -/
#guard_msgs in
#eval IO.println (TwoBuyerTest.procText TwoBuyer.Buyer2)

/--
info: b1(t1).(νt2)s⟨t2⟩.s(q1).(νq2)b1⟨q2⟩.s(r1).(νr2)b2⟨r2⟩.b1.case(b2.inl; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0), b2.inr; b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0))
-/
#guard_msgs in
#eval IO.println (TwoBuyerTest.procText TwoBuyer.Medium)

-- the runs: 14 reductions in the accept branch, 10 in the quit branch
/-- info: (15, 11) -/
#guard_msgs in
#eval ((run 20 (TwoBuyer.system true)).length, (run 20 (TwoBuyer.system false)).length)

-- the last three processes of the quit branch: Buyer2's `quit` (`b2.inr`)
-- passed on to Seller by the medium (`s.inr`), then nothing
/--
info: (νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(b2.case(s.inl; b2(a1).(νa2)s⟨a2⟩.s(d1).(νd2)b2⟨d2⟩.0, s.inr; 0) ∣ (b2.inr; 0 ∣ (s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ 0)))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(0 ∣ (s.inr; 0 ∣ (s.case(s(a2).(νd1)s⟨d1⟩.0, 0) ∣ 0)))
(νs)(νb2)(νb1)(νt1)(νt2)(νq1)(νq2)(νr1)(νr2)(0 ∣ (0 ∣ 0))
-/
#guard_msgs in
#eval IO.println ("\n".intercalate (((run 20 (TwoBuyer.system false)).drop 8).map TwoBuyerTest.procText))

-- the cyclic system, peer to peer, in the quit branch: it runs
/--
info: (νs1)(νs2)(νbb)(s1(t1).(νq1)s1⟨q1⟩.(νr1)s2⟨r1⟩.s2.case(s2(a1).(νd1)s2⟨d1⟩.0, 0) ∣ ((νt1)s1⟨t1⟩.s1(q1).bb.inr; 0 ∣ s2(r1).bb.case(s2.inl; (νa1)s2⟨a1⟩.s2(d1).0, s2.inr; 0)))
(νs1)(νs2)(νbb)(νt1)(s1(q1).bb.inr; 0 ∣ ((νq1)s1⟨q1⟩.(νr1)s2⟨r1⟩.s2.case(s2(a1).(νd1)s2⟨d1⟩.0, 0) ∣ (s2(r1).bb.case(s2.inl; (νa1)s2⟨a1⟩.s2(d1).0, s2.inr; 0) ∣ 0)))
(νs1)(νs2)(νbb)(νt1)(νq1)((νr1)s2⟨r1⟩.s2.case(s2(a1).(νd1)s2⟨d1⟩.0, 0) ∣ (bb.inr; 0 ∣ (s2(r1).bb.case(s2.inl; (νa1)s2⟨a1⟩.s2(d1).0, s2.inr; 0) ∣ 0)))
(νs1)(νs2)(νbb)(νt1)(νq1)(νr1)(s2.case(s2(a1).(νd1)s2⟨d1⟩.0, 0) ∣ (bb.case(s2.inl; (νa1)s2⟨a1⟩.s2(d1).0, s2.inr; 0) ∣ (bb.inr; 0 ∣ 0)))
(νs1)(νs2)(νbb)(νt1)(νq1)(νr1)(0 ∣ (s2.inr; 0 ∣ (s2.case(s2(a1).(νd1)s2⟨d1⟩.0, 0) ∣ 0)))
(νs1)(νs2)(νbb)(νt1)(νq1)(νr1)(0 ∣ (0 ∣ 0))
-/
#guard_msgs in
#eval IO.println (TwoBuyerTest.runText (TwoBuyer.cyclicSystem false))

-- the exercise of `Play/TwoBuyer.lean`: Buyer2, after its first move
/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove lolliR 𝟏 (((𝟏 ⊗ (𝟏 ⊸ 𝟏)) ⊕ 𝟏) & ((𝟏 ⊗ (𝟏 ⊸ 𝟏)) ⊕ 𝟏))
-/
#guard_msgs in
example : Att S true ([] ⨾ [] ⊢ TwoBuyer.Buyer2 ∷ TwoBuyer.b2 ⦂ TwoBuyer.Buyer2T) := by
  pimove equiv (TwoBuyer.tb_rules TwoBuyer.Buyer2) (TwoBuyer.tb_cert TwoBuyer.Buyer2)
  pimove
  all_goals leave_open

/-! ## 21. Exercise B5: `QClntBody` (CPT p. 12) -/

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


/-! ### The other graded exercises of `Play/PiDILL.lean`: first moves, and solutions -/

-- A1. `·; a:1 ⊢ 0 :: j:1`
/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove oneL a
-/
#guard_msgs in
example : Att S true ([] ⨾ [(a, 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

def solA1 : Der S ([] ⨾ [(a, 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏) := by
  pimove oneL a
  pimove oneR

-- A2. `·; · ⊢ a(b).0 :: a:1 ⊸ 1`
/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove lolliR 𝟏 𝟏
-/
#guard_msgs in
example : Att S true ([] ⨾ [] ⊢ .inp a b .nil ∷ a ⦂ 𝟏 ⊸ 𝟏) := by
  pimove
  all_goals leave_open

def solA2 : Der S ([] ⨾ [] ⊢ .inp a b .nil ∷ a ⦂ 𝟏 ⊸ 𝟏) := by
  pimove lolliR 𝟏 𝟏
  pimove oneL b
  pimove oneR

-- A3. `·; · ⊢ (νb)a⟨b⟩.(0 ∣ 0) :: a:1 ⊗ 1`
/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove tensorR 𝟏 𝟏 []
-/
#guard_msgs in
example : Att S true ([] ⨾ [] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊗ 𝟏) := by
  pimove
  all_goals leave_open

def solA3 : Der S ([] ⨾ [] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊗ 𝟏) := by
  pimove tensorR 𝟏 𝟏 []
  pimove oneR
  pimove oneR

-- A4. `·; a:1 ⊗ 1 ⊢ 0 :: j:1`, not typable: section 16 pins the query

-- B1. `·; · ⊢ a.case(0, a(b).0) :: a:1 & (1 ⊸ 1)`
/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove withR 𝟏 (𝟏 ⊸ 𝟏)
-/
#guard_msgs in
example : Att S true ([] ⨾ [] ⊢ .case a .nil (.inp a b .nil) ∷ a ⦂ 𝟏 & (𝟏 ⊸ 𝟏)) := by
  pimove
  all_goals leave_open

def solB1 : Der S ([] ⨾ [] ⊢ .case a .nil (.inp a b .nil) ∷ a ⦂ 𝟏 & (𝟏 ⊸ 𝟏)) := by
  pimove withR 𝟏 (𝟏 ⊸ 𝟏)
  pimove oneR
  pimove lolliR 𝟏 𝟏
  pimove oneL b
  pimove oneR

-- B2. `·; a:1 & (1 ⊸ 1) ⊢ a.inr; (νb)a⟨b⟩.0 :: j:1`
/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove withL₂ a 𝟏 (𝟏 ⊸ 𝟏)
-/
#guard_msgs in
example : Att S true ([] ⨾ [(a, 𝟏 & (𝟏 ⊸ 𝟏))] ⊢ .inr a (.nu b (.out a b .nil)) ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

def solB2 : Der S ([] ⨾ [(a, 𝟏 & (𝟏 ⊸ 𝟏))] ⊢ .inr a (.nu b (.out a b .nil)) ∷ j ⦂ 𝟏) := by
  pimove withL₂ a 𝟏 (𝟏 ⊸ 𝟏)
  pimove equiv (Proc.nu b (Proc.out a b (Proc.par Proc.nil Proc.nil)))
    (SCc.nu b (SCc.out a b (SCc.trans (SCc.par_comm Proc.nil Proc.nil) (SCc.par_nil Proc.nil))))
  pimove lolliL a 𝟏 𝟏 []
  pimove oneR
  pimove oneL a
  pimove oneR

-- B3 is sections 13, 14 and 17 (`server`, `client`, `system`); B5 is
-- `qclient` above.  B4, B5's `QSimple`, B6 and C1, as in
-- `PiDILL/MoveTest.lean`, section 10:

/-- `BClntBody2_s ≜ s.inl; (νtea)s⟨tea⟩.(νcc)s⟨cc⟩.s(r).0` (p. 11). -/
def BClntBody2 : Proc := .inl a Source.BClntBody

/-- `SrvBody2_s ≜ s.case(s(pn).s(cn).(νrc)s⟨rc⟩.0, s(pn).(νpr)s⟨pr⟩.0)`
(p. 11). -/
def SrvBody2 : Proc := .case a Source.SrvBody (.inp a e (.nu i (.out a i .nil)))

/-- `QSimple ≜ (νs)(SrvBody2_s ∣ QClntBody_s)` (p. 12). -/
def QSimple : Proc := .nu a (SrvBody2 ∣ QClntBody)

/-- `Server ≜ !c(s).SrvBody2_s` (p. 13). -/
def Server2 : Proc := .rep h a SrvBody2

/-- `BClient ≜ (νs)c⟨s⟩.BClntBody2_s` (p. 13). -/
def BClient2 : Proc := .nu a (.out h a BClntBody2)

/-- `QClient ≜ (νs)c⟨s⟩.QClntBody_s` (p. 13). -/
def QClient : Proc := .nu a (.out h a QClntBody)

/-- `SharSys ≜ (νc)(Server ∣ BClient ∣ QClient)` (p. 13), `∣` to the left. -/
def SharSys : Proc := .nu h (.par (.par Server2 BClient2) QClient)

def server2 : Der S ([] ⨾ [] ⊢ SrvBody2 ∷ a ⦂ ServerProto2) := by
  pimove withR (𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) (𝟏 ⊸ (𝟏 ⊗ 𝟏))
  · exact server
  · pimove lolliR 𝟏 (𝟏 ⊗ 𝟏)
    pimove oneL e
    pimove equiv (.nu i (.out a i (.nil ∣ .nil))) (.nu i (.out a i (.par_nil .nil)))
    pimove tensorR 𝟏 𝟏 []
    pimove oneR
    pimove oneR

def client2 : Der S ([] ⨾ [(a, ServerProto2)] ⊢ BClntBody2 ∷ j ⦂ 𝟏) := by
  pimove withL₁ a (𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) (𝟏 ⊸ (𝟏 ⊗ 𝟏))
  exact client

def system2 : Der S ([] ⨾ [] ⊢ .nu a (SrvBody2 ∣ BClntBody2) ∷ j ⦂ 𝟏) := by
  pimove cut ServerProto2 []
  · exact server2
  · exact client2

def qsimple : Der S ([] ⨾ [] ⊢ QSimple ∷ j ⦂ 𝟏) := by
  pimove cut ServerProto2 []
  · exact server2
  · exact qclient

/-- `(νn)Q ≡ Q` where `n` is not free in `Q`, from S0, Sν0 and Sν∣: the
certificate of `Q ≡ (νn)Q`, turned round. -/
def nuFresh (n : Name) (Q : Proc) : SCc :=
  .symm (.trans (.trans (.trans (.symm (.par_nil Q)) (.par (.refl Q) (.symm (.nu_nil n))))
    (.nu_par n Q .nil)) (.nu n (.par_nil Q)))

/-- `(νn)(P ∣ Q) ≡ P ∣ Q` where `n` is free in neither. -/
def nuFreshPar (n : Name) (P Q : Proc) : SCc :=
  .trans (.symm (.nu_par n P Q)) (.par (.refl P) (nuFresh n Q))

def sharSys : Der S ([] ⨾ [] ⊢ SharSys ∷ j ⦂ 𝟏) := by
  pimove equiv (.nu h (Server2 ∣ (BClient2 ∣ QClient))) (.nu h (.par_assoc Server2 BClient2 QClient))
  pimove cut (!ServerProto2) []
  · pimove bangR ServerProto2
    exact server2
  · pimove bangL h h ServerProto2
    pimove equiv (.nu l (BClient2 ∣ QClient)) (nuFreshPar l BClient2 QClient)
    pimove cut 𝟏 []
    · pimove copy ServerProto2
      pimove withL₁ a (𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) (𝟏 ⊸ (𝟏 ⊗ 𝟏))
      pimove equiv Source.BClntBodyRules clientCert
      pimove lolliL a 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏)) []
      pimove oneR
      pimove lolliL a 𝟏 (𝟏 ⊗ 𝟏) []
      pimove oneR
      pimove tensorL a 𝟏 𝟏
      pimove oneL d
      pimove oneL a
      pimove oneR
    · pimove oneL l
      pimove copy ServerProto2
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

def multi : Der S ([] ⨾ [(x, 𝟏 ⊸ 𝟏), (y, 𝟏 ⊗ 𝟏)] ⊢ .inp y w (.nu k (.out x k .nil)) ∷ j ⦂ 𝟏) := by
  pimove tensorL y 𝟏 𝟏
  pimove equiv (Proc.nu k (Proc.out x k (Proc.par Proc.nil Proc.nil)))
    (SCc.nu k (SCc.out x k (SCc.trans (SCc.par_comm Proc.nil Proc.nil) (SCc.par_nil Proc.nil))))
  pimove lolliL x 𝟏 𝟏 [(w, 𝟏), (y, 𝟏)]
  pimove oneL w
  pimove oneL y
  pimove oneR
  pimove oneL x
  pimove oneR

-- C2. A forwarder at `1 ⊗ 1`: `·; x:1 ⊗ 1 ⊢ x(w).(νv)y⟨v⟩.(0 ∣ 0) :: y:1 ⊗ 1`
/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove tensorL x 𝟏 𝟏
-/
#guard_msgs in
example : Att S true ([] ⨾ [(x, 𝟏 ⊗ 𝟏)] ⊢ .inp x w (.nu v (.out y v (.nil ∣ .nil))) ∷ y ⦂ 𝟏 ⊗ 𝟏) := by
  pimove
  all_goals leave_open

def solC2 : Der S ([] ⨾ [(x, 𝟏 ⊗ 𝟏)] ⊢ .inp x w (.nu v (.out y v (.nil ∣ .nil))) ∷ y ⦂ 𝟏 ⊗ 𝟏) := by
  pimove tensorL x 𝟏 𝟏
  pimove tensorR 𝟏 𝟏 [(w, 𝟏)]
  pimove oneL w
  pimove oneR
  pimove oneL x
  pimove oneR

-- C3. `≡` by the decider and the tactic
/-- info: true -/
#guard_msgs in
#eval scongB (.nu b (.nu c (.out a b .nil ∣ .out c d .nil))) (.nu c (.out c d .nil) ∣ .nu b (.out a b .nil))

example : Proc.nu b (.nu c (.out a b .nil ∣ .out c d .nil)) ≡ₛ
    (.nu c (.out c d .nil) ∣ .nu b (.out a b .nil)) := by
  scong

-- D1. Every process of the run of `QSimple` is typed
example : ∀ Q ∈ run 10 QSimple, Nonempty (Typ ([] ⨾ [] ⊢ Q ∷ j ⦂ 𝟏)) :=
  typedRun ⟨famOfDer qsimple⟩ 10

-- D2. The system of p. 11 can make a step, by G4
example : ∃ Q, Proc.nu a (SrvBody2 ∣ BClntBody2) ⟶ Q :=
  progress _ j ⟨famOfDer system2⟩ ⟨[a], SrvBody2, BClntBody2, rfl, .refl _⟩

end PiDILL.TutorialTest
