/-
Tests of the πDILL instance: each move on `step`, the typings of
`PiDILL/Source.lean` again by the tactic and mapped out, refusals with
their messages, a query and a pattern, the goal as the infoview shows it,
the certificates and corrupted ones, a walk, and the exercises of
`Play/PiDILL.lean` by script.  Every message is pinned: it was pasted from
Lean's output after reading it.

Code, not theory.  Names are numbers; they are written here, and shown,
as the letters of `PiDILL.Letters` (`a` is 0, …).  The names of
`PiDILL/Source.lean` are `s = a`, `tea = b`, `cc = c`, `r = d`, `pn = e`,
`cn = f`, `rc = g`, `c = h`, `pr = i`, `anon = j`, `cof = k`.
-/
import PiDILL.Tactic
import PiDILL.Source
import LeanCertify

namespace PiDILL.MoveTest

open ProofTools ProofTools.Explore DILL PiDILL PiDILL.Letters

/-! ## 1. Each move, where it applies and where it does not -/

-- T1L: `x:1` is taken out of the linear zone; the process is unchanged
#guard (S.step (.oneL a) ([] ⨾ [(b, 𝟏 ⊗ 𝟏), (a, 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏)).toOption
  == some [[] ⨾ [(b, 𝟏 ⊗ 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏]
#guard (S.step (.oneL a) ([(a, 𝟏)] ⨾ [] ⊢ .nil ∷ j ⦂ 𝟏)).toOption.isNone
#guard (S.step (.oneL a) ([] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏)).toOption.isNone
-- the names of the conclusion must be distinct (D1)
#guard (S.step (.oneL a) ([] ⨾ [(a, 𝟏)] ⊢ .nil ∷ a ⦂ 𝟏)).toOption.isNone
-- T1R: the process `0`, the type `1`, the linear zone empty; any
-- unrestricted zone
#guard (S.step .oneR ([(b, 𝟏)] ⨾ [] ⊢ .nil ∷ a ⦂ 𝟏)).toOption == some []
#guard (S.step .oneR ([] ⨾ [(b, 𝟏)] ⊢ .nil ∷ a ⦂ 𝟏)).toOption.isNone
#guard (S.step .oneR ([] ⨾ [] ⊢ .inl a .nil ∷ a ⦂ 𝟏)).toOption.isNone
#guard (S.step .oneR ([] ⨾ [] ⊢ .nil ∷ a ⦂ 𝟏 ⊗ 𝟏)).toOption.isNone
#guard (S.step .oneR ([(a, 𝟏)] ⨾ [] ⊢ .nil ∷ a ⦂ 𝟏)).toOption.isNone
-- T⊗L: the input `x(y).P` on the hypothesis's name; `y:A` and `x:B` go to
-- the head of the zone
#guard (S.step (.tensorL a 𝟏 𝟏) ([] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .inp a d .nil ∷ j ⦂ 𝟏)).toOption
  == some [[] ⨾ [(d, 𝟏), (a, 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏]
#guard (S.step (.tensorL a 𝟏 𝟏) ([] ⨾ [(a, 𝟏 ⊗ 𝟏), (b, 𝟏)] ⊢ .inp b d .nil ∷ j ⦂ 𝟏)).toOption.isNone
#guard (S.step (.tensorL a 𝟏 𝟏) ([] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏)).toOption.isNone
#guard (S.step (.tensorL a 𝟏 𝟏) ([] ⨾ [(a, 𝟏 ⊸ 𝟏)] ⊢ .inp a d .nil ∷ j ⦂ 𝟏)).toOption.isNone
-- T⊗R: `(νy)z⟨y⟩.(P ∣ Q)` on the channel provided; the zone named goes to
-- `P`, the rest to `Q`; `y` fresh
#guard (S.step (.tensorR 𝟏 𝟏 [(c, 𝟏)])
    ([] ⨾ [(c, 𝟏), (d, 𝟏)] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊗ 𝟏)).toOption
  == some [[] ⨾ [(c, 𝟏)] ⊢ .nil ∷ b ⦂ 𝟏, [] ⨾ [(d, 𝟏)] ⊢ .nil ∷ a ⦂ 𝟏]
#guard (S.step (.tensorR 𝟏 𝟏 [])
    ([] ⨾ [(c, 𝟏), (d, 𝟏)] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊗ 𝟏)).toOption
  == some [[] ⨾ [] ⊢ .nil ∷ b ⦂ 𝟏, [] ⨾ [(c, 𝟏), (d, 𝟏)] ⊢ .nil ∷ a ⦂ 𝟏]
#guard (S.step (.tensorR 𝟏 𝟏 [(e, 𝟏)])
    ([] ⨾ [(c, 𝟏), (d, 𝟏)] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊗ 𝟏)).toOption.isNone
#guard (S.step (.tensorR 𝟏 𝟏 [])
    ([] ⨾ [(c, 𝟏)] ⊢ .nu c (.out a c (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊗ 𝟏)).toOption.isNone
#guard (S.step (.tensorR 𝟏 𝟏 [])
    ([] ⨾ [] ⊢ .nu b (.out d b (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊗ 𝟏)).toOption.isNone
#guard (S.step (.tensorR 𝟏 𝟏 [])
    ([] ⨾ [] ⊢ .nu b (.out a b .nil) ∷ a ⦂ 𝟏 ⊗ 𝟏)).toOption.isNone
#guard (S.step (.tensorR 𝟏 𝟏 [])
    ([] ⨾ [] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊸ 𝟏)).toOption.isNone
-- T⊸L: `(νy)x⟨y⟩.(P ∣ Q)` on the hypothesis's name; `x:B` goes with `Q`
#guard (S.step (.lolliL a 𝟏 𝟏 [(c, 𝟏)])
    ([] ⨾ [(c, 𝟏), (a, 𝟏 ⊸ 𝟏)] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ j ⦂ 𝟏)).toOption
  == some [[] ⨾ [(c, 𝟏)] ⊢ .nil ∷ b ⦂ 𝟏, [] ⨾ [(a, 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏]
#guard (S.step (.lolliL a 𝟏 𝟏 [])
    ([] ⨾ [(a, 𝟏 ⊸ 𝟏)] ⊢ .nu b (.out a b .nil) ∷ j ⦂ 𝟏)).toOption.isNone
#guard (S.step (.lolliL a 𝟏 𝟏 [(a, 𝟏 ⊸ 𝟏)])
    ([] ⨾ [(a, 𝟏 ⊸ 𝟏)] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ j ⦂ 𝟏)).toOption.isNone
#guard (S.step (.lolliL a 𝟏 𝟏 [])
    ([] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ j ⦂ 𝟏)).toOption.isNone
-- T⊸R: the input `z(y).P` on the channel provided; `y:A` goes to the zone
#guard (S.step (.lolliR 𝟏 𝟏) ([] ⨾ [] ⊢ .inp a e .nil ∷ a ⦂ 𝟏 ⊸ 𝟏)).toOption
  == some [[] ⨾ [(e, 𝟏)] ⊢ .nil ∷ a ⦂ 𝟏]
#guard (S.step (.lolliR 𝟏 𝟏) ([] ⨾ [] ⊢ .inp b e .nil ∷ a ⦂ 𝟏 ⊸ 𝟏)).toOption.isNone
#guard (S.step (.lolliR 𝟏 𝟏) ([] ⨾ [] ⊢ .inp a e .nil ∷ a ⦂ 𝟏 ⊗ 𝟏)).toOption.isNone
-- Tcut: `(νx)(P ∣ Q)`, `P` provides `x`; `x` fresh
#guard (S.step (.cut 𝟏 []) ([] ⨾ [] ⊢ .nu a (.nil ∣ .nil) ∷ j ⦂ 𝟏)).toOption
  == some [[] ⨾ [] ⊢ .nil ∷ a ⦂ 𝟏, [] ⨾ [(a, 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏]
#guard (S.step (.cut 𝟏 []) ([] ⨾ [] ⊢ .nu j (.nil ∣ .nil) ∷ j ⦂ 𝟏)).toOption.isNone
#guard (S.step (.cut 𝟏 []) ([] ⨾ [] ⊢ .nu a .nil ∷ j ⦂ 𝟏)).toOption.isNone
-- Tcut!: `(νu)(!u(y).P ∣ Q)`; `u:A` goes to the unrestricted zone
#guard (S.step (.cutU 𝟏) ([] ⨾ [] ⊢ .nu a (.rep a b .nil ∣ .nil) ∷ j ⦂ 𝟏)).toOption
  == some [[] ⨾ [] ⊢ .nil ∷ b ⦂ 𝟏, [(a, 𝟏)] ⨾ [] ⊢ .nil ∷ j ⦂ 𝟏]
#guard (S.step (.cutU 𝟏) ([] ⨾ [] ⊢ .nu a (.rep b b .nil ∣ .nil) ∷ j ⦂ 𝟏)).toOption.isNone
-- Tcopy: `(νy)u⟨y⟩.P`, `u:A` unrestricted, stays there
#guard (S.step (.copy 𝟏) ([(h, 𝟏)] ⨾ [] ⊢ .nu a (.out h a .nil) ∷ j ⦂ 𝟏)).toOption
  == some [[(h, 𝟏)] ⨾ [(a, 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏]
#guard (S.step (.copy 𝟏) ([] ⨾ [(h, 𝟏)] ⊢ .nu a (.out h a .nil) ∷ j ⦂ 𝟏)).toOption.isNone
#guard (S.step (.copy 𝟏) ([(h, 𝟏)] ⨾ [] ⊢ .nu j (.out h j .nil) ∷ j ⦂ 𝟏)).toOption.isNone
-- T!L: `x:!A` becomes `u:A`; the premise's process is the conclusion's
-- with `x` renamed `u`
#guard (S.step (.bangL h h 𝟏) ([] ⨾ [(h, !𝟏)] ⊢ .nu a (.out h a .nil) ∷ j ⦂ 𝟏)).toOption
  == some [[(h, 𝟏)] ⨾ [] ⊢ .nu a (.out h a .nil) ∷ j ⦂ 𝟏]
#guard (S.step (.bangL h c 𝟏) ([] ⨾ [(h, !𝟏)] ⊢ .nu a (.out h a .nil) ∷ j ⦂ 𝟏)).toOption
  == some [[(c, 𝟏)] ⨾ [] ⊢ .nu a (.out c a .nil) ∷ j ⦂ 𝟏]
#guard (S.step (.bangL h c 𝟏) ([] ⨾ [(h, !𝟏)] ⊢ .nu h .nil ∷ j ⦂ 𝟏)).toOption.isNone
#guard (S.step (.bangL h c 𝟏) ([] ⨾ [(h, !𝟏)] ⊢ .out c a .nil ∷ j ⦂ 𝟏)).toOption.isNone
#guard (S.step (.bangL h h 𝟏) ([] ⨾ [(h, 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏)).toOption.isNone
-- T!R: `!z(y).Q`, the linear zone empty
#guard (S.step (.bangR 𝟏) ([] ⨾ [] ⊢ .rep a b .nil ∷ a ⦂ !𝟏)).toOption
  == some [[] ⨾ [] ⊢ .nil ∷ b ⦂ 𝟏]
#guard (S.step (.bangR 𝟏) ([] ⨾ [(c, 𝟏)] ⊢ .rep a b .nil ∷ a ⦂ !𝟏)).toOption.isNone
#guard (S.step (.bangR 𝟏) ([] ⨾ [] ⊢ .rep c b .nil ∷ a ⦂ !𝟏)).toOption.isNone
-- T⊕L, T&L1, T&L2: on the hypothesis's name; it keeps its name, at the
-- component's type
#guard (S.step (.plusL a 𝟏 (𝟏 ⊗ 𝟏)) ([] ⨾ [(a, 𝟏 ⊕ (𝟏 ⊗ 𝟏))] ⊢ .case a .nil .nil ∷ j ⦂ 𝟏)).toOption
  == some [[] ⨾ [(a, 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏, [] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏]
#guard (S.step (.plusL a 𝟏 𝟏) ([] ⨾ [(a, 𝟏 & 𝟏)] ⊢ .case a .nil .nil ∷ j ⦂ 𝟏)).toOption.isNone
#guard (S.step (.withL₁ a 𝟏 (𝟏 ⊗ 𝟏)) ([] ⨾ [(a, 𝟏 & (𝟏 ⊗ 𝟏))] ⊢ .inl a .nil ∷ j ⦂ 𝟏)).toOption
  == some [[] ⨾ [(a, 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏]
#guard (S.step (.withL₂ a 𝟏 (𝟏 ⊗ 𝟏)) ([] ⨾ [(a, 𝟏 & (𝟏 ⊗ 𝟏))] ⊢ .inr a .nil ∷ j ⦂ 𝟏)).toOption
  == some [[] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏]
#guard (S.step (.withL₁ a 𝟏 𝟏) ([] ⨾ [(a, 𝟏 & 𝟏)] ⊢ .inr a .nil ∷ j ⦂ 𝟏)).toOption.isNone
#guard (S.step (.withL₂ a 𝟏 𝟏) ([] ⨾ [(a, 𝟏 & 𝟏)] ⊢ .inl a .nil ∷ j ⦂ 𝟏)).toOption.isNone
-- T&R, T⊕R1, T⊕R2: on the channel provided
#guard (S.step (.withR 𝟏 (𝟏 ⊗ 𝟏)) ([] ⨾ [(b, 𝟏)] ⊢ .case a .nil .nil ∷ a ⦂ 𝟏 & (𝟏 ⊗ 𝟏))).toOption
  == some [[] ⨾ [(b, 𝟏)] ⊢ .nil ∷ a ⦂ 𝟏, [] ⨾ [(b, 𝟏)] ⊢ .nil ∷ a ⦂ 𝟏 ⊗ 𝟏]
#guard (S.step (.withR 𝟏 𝟏) ([] ⨾ [(b, 𝟏)] ⊢ .case b .nil .nil ∷ a ⦂ 𝟏 & 𝟏)).toOption.isNone
#guard (S.step (.plusR₁ 𝟏 (𝟏 ⊗ 𝟏)) ([] ⨾ [] ⊢ .inl a .nil ∷ a ⦂ 𝟏 ⊕ (𝟏 ⊗ 𝟏))).toOption
  == some [[] ⨾ [] ⊢ .nil ∷ a ⦂ 𝟏]
#guard (S.step (.plusR₂ 𝟏 (𝟏 ⊗ 𝟏)) ([] ⨾ [] ⊢ .inr a .nil ∷ a ⦂ 𝟏 ⊕ (𝟏 ⊗ 𝟏))).toOption
  == some [[] ⨾ [] ⊢ .nil ∷ a ⦂ 𝟏 ⊗ 𝟏]
#guard (S.step (.plusR₁ 𝟏 𝟏) ([] ⨾ [] ⊢ .inr a .nil ∷ a ⦂ 𝟏 ⊕ 𝟏)).toOption.isNone
#guard (S.step (.plusR₂ 𝟏 𝟏) ([] ⨾ [] ⊢ .inr a .nil ∷ a ⦂ 𝟏 & 𝟏)).toOption.isNone
-- ≡: the certificate proves `Q ≡ P` of the judgment's `P`; no condition
-- on names
#guard (S.step (.equiv (.nil ∣ .nil) (.par_nil .nil)) ([] ⨾ [] ⊢ .nil ∷ a ⦂ 𝟏)).toOption
  == some [[] ⨾ [] ⊢ .nil ∣ .nil ∷ a ⦂ 𝟏]
#guard (S.step (.equiv (.nil ∣ .nil) (.par_nil .nil)) ([] ⨾ [] ⊢ .nil ∣ .nil ∷ a ⦂ 𝟏)).toOption.isNone
#guard (S.step (.equiv (.nu b .nil) (.nu_par b .nil .nil)) ([] ⨾ [] ⊢ .nil ∷ a ⦂ 𝟏)).toOption.isNone
-- one step reduces in the kernel, and one refusal
example : (S.step (.tensorL a 𝟏 𝟏) ([] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .inp a d .nil ∷ j ⦂ 𝟏)).toOption
    = some [[] ⨾ [(d, 𝟏), (a, 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏] := by
  decide +kernel
example : (S.step (.lolliL a 𝟏 𝟏 []) ([] ⨾ [(a, 𝟏 ⊸ 𝟏)] ⊢ .nu b (.out a b .nil) ∷ j ⦂ 𝟏)).toOption
    = none := by
  decide +kernel

/-! ## 2. The source's typings, by the tactic, and mapped out

The typings of `PiDILL/Source.lean` (CPT pp. 9, 12-13), each built a move
at a time; `famOfDer` of each is the term of `Source.lean`, by `rfl`. -/

/-- `·; s:1⊗1 ⊢ s(r).0 :: −:1`. -/
def clientTail : Der S ([] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .inp a d .nil ∷ j ⦂ 𝟏) := by
  pimove tensorL a 𝟏 𝟏
  pimove oneL d
  pimove oneL a
  pimove oneR

/-- The certificate of `Source.client`, written out: from the rules'
client, `(νtea)s⟨tea⟩.(0 ∣ (νcc)s⟨cc⟩.(0 ∣ s(r).0))`, to the source's. -/
def clientCert : SCc :=
  let T : Proc := .inp a d .nil
  let X : Proc := .nu c (.out a c (.nil ∣ T))
  .nu b (.out a b (.trans (.trans (.par_comm .nil X) (.par_nil X))
    (.nu c (.out a c (.trans (.par_comm .nil T) (.par_nil T))))))

/-- `·; s:ServerProto ⊢ BClntBody_s :: −:1` (CPT p. 9): the source's
process is first brought by `≡` to the rules' (`Source.BClntBodyRules`),
at once, with the certificate of `Source.client`. -/
def client : Der S ([] ⨾ [(a, Source.ServerProto)] ⊢ Source.BClntBody ∷ j ⦂ 𝟏) := by
  pimove equiv Source.BClntBodyRules clientCert
  pimove lolliL a 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏)) []
  pimove oneR
  pimove lolliL a 𝟏 (𝟏 ⊗ 𝟏) []
  pimove oneR
  pimove tensorL a 𝟏 𝟏
  pimove oneL d
  pimove oneL a
  pimove oneR

/-- `·; · ⊢ SrvBody_s :: s:ServerProto` (CPT p. 9). -/
def server : Der S ([] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto) := by
  pimove lolliR 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏))
  pimove lolliR 𝟏 (𝟏 ⊗ 𝟏)
  pimove oneL f
  pimove oneL e
  pimove equiv (Proc.nu g (Proc.out a g (Proc.par Proc.nil Proc.nil)))
    (SCc.nu g (SCc.out a g (SCc.par_nil Proc.nil)))
  pimove tensorR 𝟏 𝟏 []
  pimove oneR
  pimove oneR

/-- `·; · ⊢ (νs)(SrvBody_s ∣ BClntBody_s) :: −:1` (CPT p. 9), by Tcut. -/
def system : Der S ([] ⨾ [] ⊢ .nu a (Source.SrvBody ∣ Source.BClntBody) ∷ j ⦂ 𝟏) := by
  pimove cut Source.ServerProto []
  · exact server
  · exact client

example : famOfDer clientTail = Source.clientTail := rfl
example : famOfDer client = Source.client := rfl
example : famOfDer server = Source.server := rfl
example : famOfDer system = Source.system := rfl

/-- `·; · ⊢ Server :: c:!ServerProto` (CPT p. 13), by T!R. -/
def serverRep : Der S ([] ⨾ [] ⊢ Source.Server ∷ h ⦂ (!Source.ServerProto)) := by
  pimove bangR Source.ServerProto
  exact server

/-- `c:ServerProto; · ⊢ BClient :: −:1` (CPT p. 13), by Tcopy. -/
def clientCopy : Der S ([(h, Source.ServerProto)] ⨾ [] ⊢ Source.BClient ∷ j ⦂ 𝟏) := by
  pimove copy Source.ServerProto
  pimove equiv Source.BClntBodyRules clientCert
  pimove lolliL a 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏)) []
  pimove oneR
  pimove lolliL a 𝟏 (𝟏 ⊗ 𝟏) []
  pimove oneR
  pimove tensorL a 𝟏 𝟏
  pimove oneL d
  pimove oneL a
  pimove oneR

/-- `·; · ⊢ (νc)(Server ∣ BClient) :: −:1`, by Tcut and T!L. -/
def sharedOne : Der S ([] ⨾ [] ⊢ .nu h (Source.Server ∣ Source.BClient) ∷ j ⦂ 𝟏) := by
  pimove cut (!Source.ServerProto) []
  · exact serverRep
  · pimove bangL h h Source.ServerProto
    exact clientCopy

example : famOfDer serverRep = Source.serverRep := rfl
example : famOfDer clientCopy = Source.clientCopy := rfl
example : famOfDer sharedOne = Source.sharedOne := rfl

/-! ## 3. Refusals, as the tactic shows them

The source's own process before `≡` (the rules want `x⟨y⟩.(P ∣ Q)`, the
source writes `x⟨y⟩.Q`); a typing where no move applies (`0` cannot use a
session of type `1 ⊗ 1`, and no hypothesis is weakened away); and the
distinct names of D1. -/

-- the source's client as it is written: T⊸L is refused
/--
error: the move does not apply to goal 0: T⊸L: the process is not (νy)x⟨y⟩.(P ∣ Q) on the move's name x
-/
#guard_msgs in
example : Att S true ([] ⨾ [(a, Source.ServerProto)] ⊢ Source.BClntBody ∷ j ⦂ 𝟏) := by
  pimove lolliL a 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏)) []

-- `·; a:1⊗1 ⊢ 0 :: j:1`: no move applies
/-- error: pimove: no move applies at goal 0 -/
#guard_msgs in
example : Att S true ([] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏) := by
  pimove

/--
error: the move does not apply to goal 0: T⊗L: the process is not an input x(y).P on the move's name x
-/
#guard_msgs in
example : Att S true ([] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏) := by
  pimove tensorL a 𝟏 𝟏

-- `·; a:1⊸1 ⊢ 0 :: j:1`: no move applies (no weakening)
/-- error: pimove: no move applies at goal 0 -/
#guard_msgs in
example : Att S true ([] ⨾ [(a, 𝟏 ⊸ 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏) := by
  pimove

/-- error: the move does not apply to goal 0: T1R: the linear zone is not empty -/
#guard_msgs in
example : Att S true ([] ⨾ [(a, 𝟏 ⊸ 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏) := by
  pimove oneR

-- `a:1; · ⊢ 0 :: a:1`: the names are not distinct
/-- error: the move does not apply to goal 0: T1R: the names of the judgment are not distinct -/
#guard_msgs in
example : Att S true ([(a, 𝟏)] ⨾ [] ⊢ .nil ∷ a ⦂ 𝟏) := by
  pimove oneR

-- a certificate that does not prove what the move says
/--
error: the move does not apply to goal 0: ≡: the certificate does not prove Q ≡ P, P the judgment's process
-/
#guard_msgs in
example : Att S true ([] ⨾ [] ⊢ .nil ∷ a ⦂ 𝟏) := by
  pimove equiv (.nil ∣ .nil) (.par_comm .nil .nil)

/-! ## 4. Every refusal message of `step`

Each move at a judgment where one condition fails, the message `step`
gives. -/

/-- The refusals: a move, a judgment, and which condition fails. -/
def refusals : List (Move × PJ) :=
  [ (.oneL b, [] ⨾ [(a, 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏),
    (.oneL a, [] ⨾ [(a, 𝟏)] ⊢ .nil ∷ a ⦂ 𝟏),
    (.oneR, [] ⨾ [] ⊢ .inl a .nil ∷ a ⦂ 𝟏),
    (.oneR, [] ⨾ [] ⊢ .nil ∷ a ⦂ 𝟏 ⊗ 𝟏),
    (.oneR, [] ⨾ [(b, 𝟏)] ⊢ .nil ∷ a ⦂ 𝟏),
    (.oneR, [(a, 𝟏)] ⨾ [] ⊢ .nil ∷ a ⦂ 𝟏),
    (.tensorL a 𝟏 𝟏, [] ⨾ [(a, 𝟏 ⊗ 𝟏), (b, 𝟏)] ⊢ .inp b d .nil ∷ j ⦂ 𝟏),
    (.tensorL a 𝟏 𝟏, [] ⨾ [(a, 𝟏 ⊸ 𝟏)] ⊢ .inp a d .nil ∷ j ⦂ 𝟏),
    (.tensorL a 𝟏 𝟏, [] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .inp a d .nil ∷ a ⦂ 𝟏),
    (.tensorR 𝟏 𝟏 [], [] ⨾ [] ⊢ .nu b (.out d b (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊗ 𝟏),
    (.tensorR 𝟏 𝟏 [], [] ⨾ [] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊸ 𝟏),
    (.tensorR 𝟏 𝟏 [(e, 𝟏)], [] ⨾ [(c, 𝟏)] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊗ 𝟏),
    (.tensorR 𝟏 𝟏 [], [] ⨾ [(c, 𝟏)] ⊢ .nu c (.out a c (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊗ 𝟏),
    (.tensorR 𝟏 𝟏 [], [] ⨾ [(a, 𝟏)] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ a ⦂ 𝟏 ⊗ 𝟏),
    (.lolliL a 𝟏 𝟏 [], [] ⨾ [(a, 𝟏 ⊸ 𝟏)] ⊢ .nu b (.out a b .nil) ∷ j ⦂ 𝟏),
    (.lolliL a 𝟏 𝟏 [], [] ⨾ [(a, 𝟏 ⊗ 𝟏)] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ j ⦂ 𝟏),
    (.lolliL a 𝟏 𝟏 [(a, 𝟏 ⊸ 𝟏)], [] ⨾ [(a, 𝟏 ⊸ 𝟏)] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ j ⦂ 𝟏),
    (.lolliL a 𝟏 𝟏 [], [] ⨾ [(a, 𝟏 ⊸ 𝟏)] ⊢ .nu j (.out a j (.nil ∣ .nil)) ∷ j ⦂ 𝟏),
    (.lolliL a 𝟏 𝟏 [], [] ⨾ [(a, 𝟏 ⊸ 𝟏), (a, 𝟏)] ⊢ .nu b (.out a b (.nil ∣ .nil)) ∷ j ⦂ 𝟏),
    (.lolliR 𝟏 𝟏, [] ⨾ [] ⊢ .inp b e .nil ∷ a ⦂ 𝟏 ⊸ 𝟏),
    (.lolliR 𝟏 𝟏, [] ⨾ [] ⊢ .inp a e .nil ∷ a ⦂ 𝟏 ⊗ 𝟏),
    (.lolliR 𝟏 𝟏, [(a, 𝟏)] ⨾ [] ⊢ .inp a e .nil ∷ a ⦂ 𝟏 ⊸ 𝟏),
    (.cut 𝟏 [], [] ⨾ [] ⊢ .nu a .nil ∷ j ⦂ 𝟏),
    (.cut 𝟏 [(b, 𝟏)], [] ⨾ [] ⊢ .nu a (.nil ∣ .nil) ∷ j ⦂ 𝟏),
    (.cut 𝟏 [], [] ⨾ [] ⊢ .nu j (.nil ∣ .nil) ∷ j ⦂ 𝟏),
    (.cut 𝟏 [], [(j, 𝟏)] ⨾ [] ⊢ .nu a (.nil ∣ .nil) ∷ j ⦂ 𝟏),
    (.cutU 𝟏, [] ⨾ [] ⊢ .nu a (.rep b b .nil ∣ .nil) ∷ j ⦂ 𝟏),
    (.cutU 𝟏, [] ⨾ [] ⊢ .nu j (.rep j b .nil ∣ .nil) ∷ j ⦂ 𝟏),
    (.cutU 𝟏, [(j, 𝟏)] ⨾ [] ⊢ .nu a (.rep a b .nil ∣ .nil) ∷ j ⦂ 𝟏),
    (.copy 𝟏, [(h, 𝟏)] ⨾ [] ⊢ .nu a (.inp h a .nil) ∷ j ⦂ 𝟏),
    (.copy 𝟏, [] ⨾ [(h, 𝟏)] ⊢ .nu a (.out h a .nil) ∷ j ⦂ 𝟏),
    (.copy 𝟏, [(h, 𝟏)] ⨾ [] ⊢ .nu j (.out h j .nil) ∷ j ⦂ 𝟏),
    (.copy 𝟏, [(h, 𝟏)] ⨾ [] ⊢ .nu a (.out h a .nil) ∷ h ⦂ 𝟏),
    (.bangL h h 𝟏, [] ⨾ [(h, 𝟏)] ⊢ .nil ∷ j ⦂ 𝟏),
    (.bangL h c 𝟏, [] ⨾ [(h, !𝟏)] ⊢ .nu h .nil ∷ j ⦂ 𝟏),
    (.bangL h c 𝟏, [] ⨾ [(h, !𝟏)] ⊢ .out c a .nil ∷ j ⦂ 𝟏),
    (.bangL h h 𝟏, [] ⨾ [(h, !𝟏)] ⊢ .nil ∷ h ⦂ 𝟏),
    (.bangR 𝟏, [] ⨾ [] ⊢ .rep c b .nil ∷ a ⦂ !𝟏),
    (.bangR 𝟏, [] ⨾ [] ⊢ .rep a b .nil ∷ a ⦂ 𝟏),
    (.bangR 𝟏, [] ⨾ [(c, 𝟏)] ⊢ .rep a b .nil ∷ a ⦂ !𝟏),
    (.bangR 𝟏, [(a, 𝟏)] ⨾ [] ⊢ .rep a b .nil ∷ a ⦂ !𝟏),
    (.plusL a 𝟏 𝟏, [] ⨾ [(a, 𝟏 ⊕ 𝟏)] ⊢ .case b .nil .nil ∷ j ⦂ 𝟏),
    (.plusL a 𝟏 𝟏, [] ⨾ [(a, 𝟏 & 𝟏)] ⊢ .case a .nil .nil ∷ j ⦂ 𝟏),
    (.plusL a 𝟏 𝟏, [] ⨾ [(a, 𝟏 ⊕ 𝟏)] ⊢ .case a .nil .nil ∷ a ⦂ 𝟏),
    (.withL₂ a 𝟏 𝟏, [] ⨾ [(a, 𝟏 & 𝟏)] ⊢ .inl a .nil ∷ j ⦂ 𝟏),
    (.withL₂ a 𝟏 𝟏, [] ⨾ [(a, 𝟏 ⊕ 𝟏)] ⊢ .inr a .nil ∷ j ⦂ 𝟏),
    (.withL₂ a 𝟏 𝟏, [] ⨾ [(a, 𝟏 & 𝟏)] ⊢ .inr a .nil ∷ a ⦂ 𝟏),
    (.withR 𝟏 𝟏, [] ⨾ [] ⊢ .case b .nil .nil ∷ a ⦂ 𝟏 & 𝟏),
    (.withR 𝟏 𝟏, [] ⨾ [] ⊢ .case a .nil .nil ∷ a ⦂ 𝟏 ⊕ 𝟏),
    (.withR 𝟏 𝟏, [(a, 𝟏)] ⨾ [] ⊢ .case a .nil .nil ∷ a ⦂ 𝟏 & 𝟏),
    (.withL₁ a 𝟏 𝟏, [] ⨾ [(a, 𝟏 & 𝟏)] ⊢ .inr a .nil ∷ j ⦂ 𝟏),
    (.withL₁ a 𝟏 𝟏, [] ⨾ [(a, 𝟏 ⊕ 𝟏)] ⊢ .inl a .nil ∷ j ⦂ 𝟏),
    (.withL₁ a 𝟏 𝟏, [] ⨾ [(a, 𝟏 & 𝟏)] ⊢ .inl a .nil ∷ a ⦂ 𝟏),
    (.plusR₁ 𝟏 𝟏, [] ⨾ [] ⊢ .inr a .nil ∷ a ⦂ 𝟏 ⊕ 𝟏),
    (.plusR₁ 𝟏 𝟏, [] ⨾ [] ⊢ .inl a .nil ∷ a ⦂ 𝟏 & 𝟏),
    (.plusR₁ 𝟏 𝟏, [(a, 𝟏)] ⨾ [] ⊢ .inl a .nil ∷ a ⦂ 𝟏 ⊕ 𝟏),
    (.plusR₂ 𝟏 𝟏, [] ⨾ [] ⊢ .inl a .nil ∷ a ⦂ 𝟏 ⊕ 𝟏),
    (.plusR₂ 𝟏 𝟏, [] ⨾ [] ⊢ .inr a .nil ∷ a ⦂ 𝟏 & 𝟏),
    (.plusR₂ 𝟏 𝟏, [(a, 𝟏)] ⨾ [] ⊢ .inr a .nil ∷ a ⦂ 𝟏 ⊕ 𝟏),
    (.equiv (.nil ∣ .nil) (.par_nil .nil), [] ⨾ [] ⊢ .nil ∣ .nil ∷ a ⦂ 𝟏) ]

/-- What `step` says at each refusal: its message, or `applies`. -/
def refusalMessages : List String :=
  refusals.map fun (m, J) => match S.step m J with
    | .error s => s
    | .ok _ => "applies"

/--
info: ["T1L: the hypothesis x:1 is not in the linear zone", "T1L: the names of the judgment are not distinct",
  "T1R: the process is not 0", "T1R: the type provided is not 1", "T1R: the linear zone is not empty",
  "T1R: the names of the judgment are not distinct", "T⊗L: the process is not an input x(y).P on the move's name x",
  "T⊗L: the hypothesis x:A ⊗ B is not in the linear zone", "T⊗L: the names of the judgment are not distinct",
  "T⊗R: the process is not (νy)z⟨y⟩.(P ∣ Q), z the channel provided", "T⊗R: the type provided is not this tensor",
  "T⊗R: the zone named for the first premise is not part of the linear zone", "T⊗R: the name sent is not fresh",
  "T⊗R: the names of the judgment are not distinct", "T⊸L: the process is not (νy)x⟨y⟩.(P ∣ Q) on the move's name x",
  "T⊸L: the hypothesis x:A ⊸ B is not in the linear zone",
  "T⊸L: the zone named for the first premise is not part of the rest of the linear zone",
  "T⊸L: the name sent is not fresh", "T⊸L: the names of the judgment are not distinct",
  "T⊸R: the process is not an input z(y).P on the channel provided", "T⊸R: the type provided is not this implication",
  "T⊸R: the names of the judgment are not distinct", "Tcut: the process is not (νx)(P ∣ Q)",
  "Tcut: the zone named for the first premise is not part of the linear zone", "Tcut: the name cut is not fresh",
  "Tcut: the names of the judgment are not distinct", "Tcut!: the process is not (νu)(!u(y).P ∣ Q)",
  "Tcut!: the name cut is not fresh", "Tcut!: the names of the judgment are not distinct",
  "Tcopy: the process is not (νy)u⟨y⟩.P", "Tcopy: the hypothesis u:A is not in the unrestricted zone",
  "Tcopy: the name sent is not fresh", "Tcopy: the names of the judgment are not distinct",
  "T!L: the hypothesis x:!A is not in the linear zone", "T!L: the name x is bound in the process",
  "T!L: the process is not P{x/u} for the P it gives back", "T!L: the names of the judgment are not distinct",
  "T!R: the process is not !z(y).Q on the channel provided", "T!R: the type provided is not this formula",
  "T!R: the linear zone is not empty", "T!R: the names of the judgment are not distinct",
  "T⊕L: the process is not x.case(P, Q) on the move's name x", "T⊕L: the hypothesis x:A ⊕ B is not in the linear zone",
  "T⊕L: the names of the judgment are not distinct", "T&L2: the process is not x.inr; P on the move's name x",
  "T&L2: the hypothesis x:A & B is not in the linear zone", "T&L2: the names of the judgment are not distinct",
  "T&R: the process is not z.case(P, Q) on the channel provided", "T&R: the type provided is not this formula",
  "T&R: the names of the judgment are not distinct", "T&L1: the process is not x.inl; P on the move's name x",
  "T&L1: the hypothesis x:A & B is not in the linear zone", "T&L1: the names of the judgment are not distinct",
  "T⊕R1: the process is not z.inl; P on the channel provided", "T⊕R1: the type provided is not this formula",
  "T⊕R1: the names of the judgment are not distinct", "T⊕R2: the process is not z.inr; P on the channel provided",
  "T⊕R2: the type provided is not this formula", "T⊕R2: the names of the judgment are not distinct",
  "≡: the certificate does not prove Q ≡ P, P the judgment's process"]
-/
#guard_msgs in
#eval refusalMessages

/-! ## 5, 6. A query, a pattern, the goal as the infoview shows it, and
where the proof is

In order, at the source's client: a query (the certificate of `≡` that
puts `0 ∣` under the first output); a pattern that one move fills; a
query after it; the pattern `lolliL`, filled; the goal after it, as
`trace_state` prints it; and the attempt as `where` draws it.  Then, at
the server, a query by the beginning of a name. -/

/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove equiv (Proc.nu b (Proc.out a b (Proc.par Proc.nil (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))))) (SCc.nu b (SCc.out a b (SCc.trans (SCc.par_comm Proc.nil (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))) (SCc.par_nil (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))))))
---
info: Try this:
  [apply] pimove equiv (Proc.nu b (Proc.out a b (Proc.par Proc.nil (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))))) (SCc.nu b (SCc.out a b (SCc.trans (SCc.par_comm Proc.nil (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))) (SCc.par_nil (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))))))
---
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove lolliL a 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏)) []
---
info: Try this:
  [apply] pimove lolliL a 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏)) []
---
info:   ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0 :: j:1   by ≡ from (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.a(d).0)
    ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.a(d).0) :: j:1   by T⊸L a:1 ⊸ (1 ⊸ (1 ⊗ 1)) []
>     ? ·; · ⊢ 0 :: b:1
      ? ·; a:1 ⊸ (1 ⊗ 1) ⊢ (νc)a⟨c⟩.a(d).0 :: j:1
  at 0.0: open goal 0; 2 open in all
---
trace: ⊢ Att S   ·; · ⊢ 0 :: b:1

⊢ Att S   ·; a:1 ⊸ (1 ⊗ 1) ⊢ (νc)a⟨c⟩.a(d).0 :: j:1
-/
#guard_msgs in
example : Att S true ([] ⨾ [(a, Source.ServerProto)] ⊢ Source.BClntBody ∷ j ⦂ 𝟏) := by
  pimove
  pimove equiv
  pimove
  pimove lolliL
  trace_state
  pimove where
  all_goals leave_open

/--
info: Try this:
  [apply] pimove lolliR 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏))
---
info: pimove: at goal 0, 1 move whose name begins with `lo` applies; no move is made. Try these:
  [apply] pimove lolliR 𝟏 (𝟏 ⊗ 𝟏)
-/
#guard_msgs in
example : Att S true ([] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto) := by
  pimove lolliR
  pimove lo
  all_goals leave_open

-- a pattern that no move fills, and a goal that is not there
/--
error: pimove: no candidate move of this form applies at goal 0; write its arguments out, or `pimove` alone to see the moves that apply
-/
#guard_msgs in
example : Att S true ([] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto) := by
  pimove tensorL

/-- error: there is no goal 1: the open goals are 0 to 0 -/
#guard_msgs in
example : Att S true ([] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto) := by
  pimove at 1

/-! ## 7. The certificates, checked with no tactic; corrupted ones, rejected -/

def treeCert := Cert.certifier step_sound
def scriptCert := certifier step_sound

/-- info: R3 passes: the evaluation path of treeCert is structural -/
#guard_msgs in
#certify_structural PiDILL.MoveTest.treeCert

/-- info: R2 passes: the property of treeCert mentions no budget -/
#guard_msgs in
#certify_statement PiDILL.MoveTest.treeCert

/--
info: R3 passes: the evaluation path of scriptCert is structural
---
info: R3 note: the evaluation path of scriptCert reaches 1 @[implemented_by] constant(s); under route := kernel the kernel reduces their reference definitions, so this is not an error:
• Nat.repr [Init.Data.Repr]: @[implemented_by]: the compiled code is not the definition
    via [PiDILL.MoveTest.scriptCert,
 ProofTools.Explore.run,
 ProofTools.Explore.Att.run,
 ProofTools.Explore.Att.runFrom,
 ProofTools.Explore.Cursor.runFrom,
 ProofTools.Explore.Cursor.runFrom._f,
 ProofTools.Explore.Cursor.step,
 instToStringNat,
 Nat.repr]
-/
#guard_msgs in
#certify_structural PiDILL.MoveTest.scriptCert

/-- The certificate of `≡` in the server: `(νrc)s⟨rc⟩.(0 ∣ 0) ≡ (νrc)s⟨rc⟩.0`. -/
def rcCert : SCc := .nu g (.out a g (.par_nil .nil))

/-- The tree of moves of `server`, written out. -/
def serverTree : Cert S :=
  .mk (.lolliR 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏))) [.mk (.lolliR 𝟏 (𝟏 ⊗ 𝟏)) [.mk (.oneL f) [.mk (.oneL e)
    [.mk (.equiv (.nu g (.out a g (.nil ∣ .nil))) rcCert)
      [.mk (.tensorR 𝟏 𝟏 []) [.mk .oneR [], .mk .oneR []]]]]]]

example : server.cert = serverTree := rfl

/-- The script of `server`, written out: its lines by the tactic. -/
def serverScript : Script S :=
  [⟨0, .lolliR 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏))⟩, ⟨0, .lolliR 𝟏 (𝟏 ⊗ 𝟏)⟩, ⟨0, .oneL f⟩, ⟨0, .oneL e⟩,
   ⟨0, .equiv (.nu g (.out a g (.nil ∣ .nil))) rcCert⟩, ⟨0, .tensorR 𝟏 𝟏 []⟩, ⟨0, .oneR⟩,
   ⟨0, .oneR⟩]

example : server.script = serverScript := rfl

-- the two checks, reduced by the kernel; the typing from each
example : Cert.check ([] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto) serverTree = true := by
  decide +kernel
example : derives S ([] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto) serverScript = true := by
  decide +kernel

/-- The kernel checks the tree; the result is the typing. -/
def serverByTree : Typ ([] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto) :=
  treeCert.verdict _ serverTree

/-- The kernel runs the script; the result is the typing. -/
def serverByScript : Typ ([] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto) :=
  scriptCert.verdict _ serverScript

example : serverByTree = Source.server := rfl

example : Der.ofCert ([] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto) serverTree
    (by decide +kernel) = server := rfl

-- a wrong certificate of `≡`: `0 ∣ 0 ≡ 0 ∣ 0` is not about the server's
-- process
theorem bad_cong_rejected :
    treeCert.check ([] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto)
      (.mk (.lolliR 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏))) [.mk (.lolliR 𝟏 (𝟏 ⊗ 𝟏)) [.mk (.oneL f) [.mk (.oneL e)
        [.mk (.equiv (.nu g (.out a g (.nil ∣ .nil))) (.nu g (.out a g (.par_comm .nil .nil))))
          [.mk (.tensorR 𝟏 𝟏 []) [.mk .oneR [], .mk .oneR []]]]]]]) = false := by
  decide +kernel

-- a wrong division: `pn:1` given to the premise of T⊗R that has `0`
-- and nothing to use it
theorem bad_move_rejected :
    treeCert.check ([] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto)
      (.mk (.lolliR 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏))) [.mk (.lolliR 𝟏 (𝟏 ⊗ 𝟏)) [.mk (.oneL f)
        [.mk (.equiv (.nu g (.out a g (.nil ∣ .nil))) rcCert)
          [.mk (.tensorR 𝟏 𝟏 [(e, 𝟏)]) [.mk .oneR [], .mk .oneR []]]]]]) = false := by
  decide +kernel

-- a tree that stops early: the second premise of T⊗R has no subtree
theorem short_tree_rejected :
    treeCert.check ([] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto)
      (.mk (.lolliR 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏))) [.mk (.lolliR 𝟏 (𝟏 ⊗ 𝟏)) [.mk (.oneL f) [.mk (.oneL e)
        [.mk (.equiv (.nu g (.out a g (.nil ∣ .nil))) rcCert)
          [.mk (.tensorR 𝟏 𝟏 []) [.mk .oneR []]]]]]]) = false := by
  decide +kernel

-- a script with a wrong line: T1L on a name that is not there
theorem bad_script_rejected :
    scriptCert.check ([] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto)
      [⟨0, .lolliR 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏))⟩, ⟨0, .lolliR 𝟏 (𝟏 ⊗ 𝟏)⟩, ⟨0, .oneL f⟩, ⟨0, .oneL g⟩,
       ⟨0, .equiv (.nu g (.out a g (.nil ∣ .nil))) rcCert⟩, ⟨0, .tensorR 𝟏 𝟏 []⟩, ⟨0, .oneR⟩,
       ⟨0, .oneR⟩] = false := by
  decide +kernel

-- a script that stops early
theorem short_script_rejected :
    scriptCert.check ([] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto)
      (serverScript.take 7) = false := by
  decide +kernel

/-! ## 8. A typing, walked: by the command, and as a tactic block -/

set_option walk.offer false in
/--
info:   ·; · ⊢ a(e).a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊸ (1 ⊗ 1))   by T⊸R 1 ⊸ (1 ⊸ (1 ⊗ 1))
    ·; e:1 ⊢ a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊗ 1)   by T⊸R 1 ⊸ (1 ⊗ 1)
>     ·; f:1, e:1 ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by T1L f:1
        0: ·; e:1 ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by T1L e:1   [closed]
  at 0.0: 1 premise; no open goals
-/
#guard_msgs in
#walk server down 0 down 0

set_option walk.offer false in
/--
info:   ·; · ⊢ (νa)(a(e).a(f).(νg)a⟨g⟩.0 ∣ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0) :: j:1   by Tcut (1 ⊸ (1 ⊸ (1 ⊗ 1))) []
>   ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(νc)a⟨c⟩.a(d).0 :: j:1   by ≡ from (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.(0 ∣ a(d).0))
      0: ·; a:1 ⊸ (1 ⊸ (1 ⊗ 1)) ⊢ (νb)a⟨b⟩.(0 ∣ (νc)a⟨c⟩.(0 ∣ a(d).0)) :: j:1   by T⊸L a:1 ⊸ (1 ⊸ (1 ⊗ 1)) []   [closed]
  at 1: 1 premise; no open goals
-/
#guard_msgs in
#walk system down 1

-- with the motions offered
/--
info:   ·; · ⊢ a(e).a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊸ (1 ⊗ 1))   by T⊸R 1 ⊸ (1 ⊸ (1 ⊗ 1))
    ·; e:1 ⊢ a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊗ 1)   by T⊸R 1 ⊸ (1 ⊗ 1)
      ·; f:1, e:1 ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by T1L f:1
        ·; e:1 ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by T1L e:1
>         ·; · ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by ≡ from (νg)a⟨g⟩.(0 ∣ 0)
            0: ·; · ⊢ (νg)a⟨g⟩.(0 ∣ 0) :: a:1 ⊗ 1   by T⊗R 1 ⊗ 1 []   [closed]
  at 0.0.0.0: 1 premise; no open goals
---
info: Motions from here:
  [apply] down 0
  [apply] up
  [apply] top
-/
#guard_msgs in
#walk server down 0 down 0 down 0 down 0

/--
trace: ⊢ Walk server
      ·; · ⊢ a(e).a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊸ (1 ⊗ 1))   by T⊸R 1 ⊸ (1 ⊸ (1 ⊗ 1))
    >   ·; e:1 ⊢ a(f).(νg)a⟨g⟩.0 :: a:1 ⊸ (1 ⊗ 1)   by T⊸R 1 ⊸ (1 ⊗ 1)
          0: ·; f:1, e:1 ⊢ (νg)a⟨g⟩.0 :: a:1 ⊗ 1   by T1L f:1   [closed]
      at 0: 1 premise; no open goals
-/
#guard_msgs in
example : Walk server := by
  down 0
  trace_state

/-! ## 9. The map out

Section 2 has `famOfDer d = <the term of Source.lean>` by `rfl` for the
seven typings of the source; section 7 has the typing from the tree of
moves equal to `Source.server`.  One more: the map out of `clientTail`
written with the constructors of `Typ`. -/

example : famOfDer clientTail =
    .tensorL a d 𝟏 𝟏 [] (.refl _) (by decide)
      (.oneL d [(a, 𝟏)] (.refl _) (by decide)
        (.oneL a [] (.refl _) (by decide) (.oneR (by decide)))) := rfl

/-! ## 10. The exercises of `Play/PiDILL.lean`

The source's examples (CPT pp. 9-13; `campaign/plan.md`, Q4): for each,
the moves offered at its first step, and a typing built by the tactic.
The processes of pp. 11-13 that `Source.lean` does not have are written
here, as there, with `N = I = 1`. -/

/-- `ServerProto2 ≜ (N ⊸ I ⊸ (N ⊗ 1)) & (N ⊸ (I ⊗ 1))` (CPT p. 11). -/
def ServerProto2 : Form := (𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) & (𝟏 ⊸ (𝟏 ⊗ 𝟏))

/-- `BClntBody2_s ≜ s.inl; (νtea)s⟨tea⟩.(νcc)s⟨cc⟩.s(r).0` (p. 11). -/
def BClntBody2 : Proc := .inl a Source.BClntBody

/-- `SrvBody2_s ≜ s.case(s(pn).s(cn).(νrc)s⟨rc⟩.0, s(pn).(νpr)s⟨pr⟩.0)`
(p. 11). -/
def SrvBody2 : Proc := .case a Source.SrvBody (.inp a e (.nu i (.out a i .nil)))

/-- `QClntBody_s ≜ s.inr; (νcof)s⟨cof⟩.s(pr).0` (p. 12). -/
def QClntBody : Proc := .inr a (.nu k (.out a k (.inp a i .nil)))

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

-- 1. `·; s:ServerProto ⊢ BClntBody_s :: −:1`, `·; · ⊢ SrvBody_s ::
-- s:ServerProto`, their cut: section 2.  The first moves:
/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove equiv (Proc.nu b (Proc.out a b (Proc.par Proc.nil (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))))) (SCc.nu b (SCc.out a b (SCc.trans (SCc.par_comm Proc.nil (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))) (SCc.par_nil (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))))))
-/
#guard_msgs in
example : Att S true ([] ⨾ [(a, Source.ServerProto)] ⊢ Source.BClntBody ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove lolliR 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏))
-/
#guard_msgs in
example : Att S true ([] ⨾ [] ⊢ Source.SrvBody ∷ a ⦂ Source.ServerProto) := by
  pimove
  all_goals leave_open

/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove equiv (Proc.nu a (Proc.par (Proc.nu b (Proc.out a b (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil))))) (Proc.inp a e (Proc.inp a f (Proc.nu g (Proc.out a g Proc.nil)))))) (SCc.nu a (SCc.par_comm (Proc.nu b (Proc.out a b (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil))))) (Proc.inp a e (Proc.inp a f (Proc.nu g (Proc.out a g Proc.nil))))))
-/
#guard_msgs in
example : Att S true ([] ⨾ [] ⊢ .nu a (Source.SrvBody ∣ Source.BClntBody) ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

-- 2. The same at `ServerProto2` (p. 11)
/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove withR (𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) (𝟏 ⊸ (𝟏 ⊗ 𝟏))
-/
#guard_msgs in
example : Att S true ([] ⨾ [] ⊢ SrvBody2 ∷ a ⦂ ServerProto2) := by
  pimove
  all_goals leave_open

/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove withL₁ a (𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) (𝟏 ⊸ (𝟏 ⊗ 𝟏))
-/
#guard_msgs in
example : Att S true ([] ⨾ [(a, ServerProto2)] ⊢ BClntBody2 ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove equiv (Proc.nu a (Proc.par (Proc.inl a (Proc.nu b (Proc.out a b (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))))) (Proc.case a (Proc.inp a e (Proc.inp a f (Proc.nu g (Proc.out a g Proc.nil)))) (Proc.inp a e (Proc.nu i (Proc.out a i Proc.nil)))))) (SCc.nu a (SCc.par_comm (Proc.inl a (Proc.nu b (Proc.out a b (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))))) (Proc.case a (Proc.inp a e (Proc.inp a f (Proc.nu g (Proc.out a g Proc.nil)))) (Proc.inp a e (Proc.nu i (Proc.out a i Proc.nil))))))
-/
#guard_msgs in
example : Att S true ([] ⨾ [] ⊢ .nu a (SrvBody2 ∣ BClntBody2) ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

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

-- 3. `QClntBody`, `QSimple` (p. 12)
/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove withL₂ a (𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) (𝟏 ⊸ (𝟏 ⊗ 𝟏))
-/
#guard_msgs in
example : Att S true ([] ⨾ [(a, ServerProto2)] ⊢ QClntBody ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove equiv (Proc.nu a (Proc.par (Proc.inr a (Proc.nu k (Proc.out a k (Proc.inp a i Proc.nil)))) (Proc.case a (Proc.inp a e (Proc.inp a f (Proc.nu g (Proc.out a g Proc.nil)))) (Proc.inp a e (Proc.nu i (Proc.out a i Proc.nil)))))) (SCc.nu a (SCc.par_comm (Proc.inr a (Proc.nu k (Proc.out a k (Proc.inp a i Proc.nil)))) (Proc.case a (Proc.inp a e (Proc.inp a f (Proc.nu g (Proc.out a g Proc.nil)))) (Proc.inp a e (Proc.nu i (Proc.out a i Proc.nil))))))
-/
#guard_msgs in
example : Att S true ([] ⨾ [] ⊢ QSimple ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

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

def qsimple : Der S ([] ⨾ [] ⊢ QSimple ∷ j ⦂ 𝟏) := by
  pimove cut ServerProto2 []
  · exact server2
  · exact qclient

-- 4. The shared server (p. 13).  `SharSys` is typed as `W4` of
-- `campaign/rule-table.md` says: `≡` to `(νc)(Server ∣ (BClient ∣
-- QClient))`, Tcut on `c:!ServerProto2`, T!L, then `≡` to
-- `(νn)(BClient ∣ QClient)` with a fresh `n` (here `l`), and Tcut on `n:1`.
/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove equiv (Proc.nu h (Proc.par (Proc.nu a (Proc.out h a (Proc.inr a (Proc.nu k (Proc.out a k (Proc.inp a i Proc.nil)))))) (Proc.par (Proc.rep h a (Proc.case a (Proc.inp a e (Proc.inp a f (Proc.nu g (Proc.out a g Proc.nil)))) (Proc.inp a e (Proc.nu i (Proc.out a i Proc.nil))))) (Proc.nu a (Proc.out h a (Proc.inl a (Proc.nu b (Proc.out a b (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil))))))))))) (SCc.nu h (SCc.par_comm (Proc.nu a (Proc.out h a (Proc.inr a (Proc.nu k (Proc.out a k (Proc.inp a i Proc.nil)))))) (Proc.par (Proc.rep h a (Proc.case a (Proc.inp a e (Proc.inp a f (Proc.nu g (Proc.out a g Proc.nil)))) (Proc.inp a e (Proc.nu i (Proc.out a i Proc.nil))))) (Proc.nu a (Proc.out h a (Proc.inl a (Proc.nu b (Proc.out a b (Proc.nu c (Proc.out a c (Proc.inp a d Proc.nil)))))))))))
-/
#guard_msgs in
example : Att S true ([] ⨾ [] ⊢ SharSys ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove bangR ((𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) & (𝟏 ⊸ (𝟏 ⊗ 𝟏)))
-/
#guard_msgs in
example : Att S true ([] ⨾ [] ⊢ Server2 ∷ h ⦂ (!ServerProto2)) := by
  pimove
  all_goals leave_open

/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove copy ((𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) & (𝟏 ⊸ (𝟏 ⊗ 𝟏)))
-/
#guard_msgs in
example : Att S true ([(h, ServerProto2)] ⨾ [] ⊢ BClient2 ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove copy ((𝟏 ⊸ (𝟏 ⊸ (𝟏 ⊗ 𝟏))) & (𝟏 ⊸ (𝟏 ⊗ 𝟏)))
-/
#guard_msgs in
example : Att S true ([(h, ServerProto2)] ⨾ [] ⊢ QClient ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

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

-- 5. `x:A⊸1, y:A⊗1 ⊢ y(w).(νk)x⟨k⟩.0 :: −:1` (p. 9), at `A = 1` and
-- modulo `≡` (W5)
/--
info: pimove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] pimove tensorL y 𝟏 𝟏
-/
#guard_msgs in
example : Att S true ([] ⨾ [(x, 𝟏 ⊸ 𝟏), (y, 𝟏 ⊗ 𝟏)] ⊢ .inp y w (.nu k (.out x k .nil)) ∷ j ⦂ 𝟏) := by
  pimove
  all_goals leave_open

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

-- the typings, mapped out, are typings (their types are what was asked)
example : Typ ([] ⨾ [] ⊢ SharSys ∷ j ⦂ 𝟏) := famOfDer sharSys
example : Typ ([] ⨾ [] ⊢ QSimple ∷ j ⦂ 𝟏) := famOfDer qsimple
example : Typ ([] ⨾ [] ⊢ .nu a (SrvBody2 ∣ BClntBody2) ∷ j ⦂ 𝟏) := famOfDer system2

end PiDILL.MoveTest
