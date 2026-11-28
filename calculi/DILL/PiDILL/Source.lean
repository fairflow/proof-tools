/-
The source's worked typings, as terms of the family `Typ`: each written
with the family's constructors only.  A check of the transcription: it
imports the theory file only.

Source: CPT §3.3.1 (p. 9), §3.4.1 (p. 11), §3.5.1 (pp. 12-13).  The
base types are `N = I = 1`, as the source sets them (p. 9).  Names are
numbered; the anonymous channel `−` of the source is a name that occurs
nowhere else (`anon`).  Theory file: it ends with its bound on axioms.
-/
import PiDILL.Typing

namespace PiDILL.Source

open DILL Proc

/-! ## Names and types -/

/-- The names of the examples. -/
def s : Name := 0
def tea : Name := 1
def cc : Name := 2
def r : Name := 3
def pn : Name := 4
def cn : Name := 5
def rc : Name := 6
def c : Name := 7
def pr : Name := 8
def anon : Name := 9
def cof : Name := 10

/-- `ServerProto ≜ N ⊸ I ⊸ (N ⊗ 1)`, with `N = I = 1` (CPT p. 9). -/
def ServerProto : Form := 𝟏 ⊸ 𝟏 ⊸ (𝟏 ⊗ 𝟏)

/-! ## §3.3.1: one client, one server (CPT p. 9) -/

/-- `BClntBody_s ≜ (νtea)s⟨tea⟩.(νcc)s⟨cc⟩.s(r).0`. -/
def BClntBody : Proc := .nu tea (.out s tea (.nu cc (.out s cc (.inp s r .nil))))

/-- The client as the rules build it: each sent name's provider is `0`,
composed in parallel with the continuation. -/
def BClntBodyRules : Proc :=
  .nu tea (.out s tea (.nil ∣ .nu cc (.out s cc (.nil ∣ .inp s r .nil))))

/-- `·; s:1⊗1 ⊢ s(r).0 :: −:1`: T⊗L, then T1L twice, then T1R. -/
def clientTail : Typ ([] ⨾ [(s, 𝟏 ⊗ 𝟏)] ⊢ .inp s r .nil ∷ anon ⦂ 𝟏) :=
  .tensorL s r 𝟏 𝟏 [] (.refl _) (by decide)
    (.oneL r [(s, 𝟏)] (.refl _) (by decide)
      (.oneL s [] (.refl _) (by decide)
        (.oneR (by decide))))

/-- `·; s:ServerProto ⊢ BClntBody_s :: −:1` (CPT p. 9), through the
rules' own process and then `≡` (S0, S∣C under the prefixes). -/
def client : Typ ([] ⨾ [(s, ServerProto)] ⊢ BClntBody ∷ anon ⦂ 𝟏) :=
  .equiv
    (.nu tea (.out s tea (SCong.trans (SCong.trans (.par_comm _ _) (.par_nil _))
      (.nu cc (.out s cc (SCong.trans (.par_comm _ _) (.par_nil _)))))))
    (.lolliL s tea 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏)) [] [] (.refl _) (by decide) (by decide)
      (.oneR (by decide))
      (.lolliL s cc 𝟏 (𝟏 ⊗ 𝟏) [] [] (.refl _) (by decide) (by decide)
        (.oneR (by decide))
        clientTail))

/-- `SrvBody_s ≜ s(pn).s(cn).(νrc)s⟨rc⟩.0` (CPT p. 9, where the dot
after `s(cn)` is missing). -/
def SrvBody : Proc := .inp s pn (.inp s cn (.nu rc (.out s rc .nil)))

/-- `·; · ⊢ SrvBody_s :: s:ServerProto` (CPT p. 9: "straightforward to
see"): T⊸R twice, T1L twice, T⊗R with T1R twice, and `≡` for the final
`0 ∣ 0`. -/
def server : Typ ([] ⨾ [] ⊢ SrvBody ∷ s ⦂ ServerProto) :=
  .lolliR (by decide)
    (.lolliR (by decide)
      (.oneL cn [(pn, 𝟏)] (.refl _) (by decide)
        (.oneL pn [] (.refl _) (by decide)
          (.equiv (.nu rc (.out s rc (.par_nil _)))
            (.tensorR [] [] (.refl _) (by decide) (by decide)
              (.oneR (by decide)) (.oneR (by decide)))))))

/-- `·; · ⊢ (νs)(SrvBody_s ∣ BClntBody_s) :: −:1` (CPT p. 9), by Tcut. -/
def system : Typ ([] ⨾ [] ⊢ .nu s (SrvBody ∣ BClntBody) ∷ anon ⦂ 𝟏) :=
  .cut s ServerProto [] [] (.refl _) (by decide) (by decide) server client

/-! ## §3.5.1: a replicated server (CPT pp. 12-13), with `ServerProto` -/

/-- `Server ≜ !c(s).SrvBody_s`, here with `ServerProto` in place of the
source's `ServerProto2`. -/
def Server : Proc := .rep c s SrvBody

/-- `·; · ⊢ Server :: c:!ServerProto`, by T!R. -/
def serverRep : Typ ([] ⨾ [] ⊢ Server ∷ c ⦂ (!ServerProto)) :=
  .bangR (by decide) server

/-- `BClient ≜ (νs)c⟨s⟩.BClntBody_s`; `c:ServerProto; · ⊢ BClient :: −:1`
by Tcopy (CPT p. 13). -/
def BClient : Proc := .nu s (.out c s BClntBody)

def clientCopy : Typ ([(c, ServerProto)] ⨾ [] ⊢ BClient ∷ anon ⦂ 𝟏) :=
  .copy c s ServerProto (.head _) (by decide) (by decide)
    (by
      -- `client` with the unrestricted zone `c:ServerProto` added: its
      -- rules again, at the larger zone.
      exact .equiv
        (.nu tea (.out s tea (SCong.trans (SCong.trans (.par_comm _ _) (.par_nil _))
          (.nu cc (.out s cc (SCong.trans (.par_comm _ _) (.par_nil _)))))))
        (.lolliL s tea 𝟏 (𝟏 ⊸ (𝟏 ⊗ 𝟏)) [] [] (.refl _) (by decide) (by decide)
          (.oneR (by decide))
          (.lolliL s cc 𝟏 (𝟏 ⊗ 𝟏) [] [] (.refl _) (by decide) (by decide)
            (.oneR (by decide))
            (.tensorL s r 𝟏 𝟏 [] (.refl _) (by decide)
              (.oneL r [(s, 𝟏)] (.refl _) (by decide)
                (.oneL s [] (.refl _) (by decide)
                  (.oneR (by decide))))))))

/-- `·; · ⊢ (νc)(Server ∣ BClient) :: −:1`, by Tcut and T!L: the cut is at
`!ServerProto` on `c`, and T!L turns the linear `c:!ServerProto` into the
unrestricted `c:ServerProto` (`P{c/c}` is `P`). -/
def sharedOne : Typ ([] ⨾ [] ⊢ .nu c (Server ∣ BClient) ∷ anon ⦂ 𝟏) :=
  .cut c (!ServerProto) [] [] (.refl _) (by decide) (by decide) serverRep
    (.bangL c c ServerProto [] (.refl _) (by decide) (by decide) (by decide) clientCopy)

end PiDILL.Source

#axioms_within_file [propext, Quot.sound]
