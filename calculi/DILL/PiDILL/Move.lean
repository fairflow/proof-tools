/-
πDILL as a proof system of the explorer: the moves, the function `step`,
the soundness of the moves for the family `Typ` (S1, `step_sound`), and
that `step` allows every instance of every rule (S2, `famToDer`).

A move names a rule of CPT Fig. 2 (or the closure under `≡`) by its data:
what the family's constructor takes explicitly and the judgment cannot
give.  The names a process binds (the `y` of `x(y).P`, the cut name, the
sent name) and its parts are read off the judgment's process; a move whose
process has the wrong form is refused, with a message that says so.  Every
move but `equiv` checks the rule's distinct names (D1) and, where the rule
has one, its fresh name (D3).

Theory file: it ends with its bound on axioms.
-/
import ProofTools.Explore
import PiDILL.Perm
import PiDILL.Cong
import PiDILL.Basic

namespace PiDILL

open ProofTools ProofTools.Explore DILL Proc

/-! ## The parts of a process -/

namespace Proc

/-- The name a prefix binds or sends: `y` of `(νy)P`, `x⟨y⟩.P`, `x(y).P`,
`!x(y).P`; `0` for the others. -/
def headName : Proc → Name
  | nu y _ => y
  | out _ y _ => y
  | inp _ y _ => y
  | rep _ y _ => y
  | _ => 0

/-- The subject of a prefix: `x` of `x⟨y⟩.P`, `x(y).P`, `!x(y).P`,
`x.inl; P`, `x.inr; P`, `x.case(P, Q)`; `0` for the others. -/
def headSubj : Proc → Name
  | out x _ _ => x
  | inp x _ _ => x
  | rep x _ _ => x
  | inl x _ => x
  | inr x _ => x
  | case x _ _ => x
  | _ => 0

/-- The (first) continuation: `P` of `P ∣ Q`, of each prefix `….P`, of
`x.case(P, Q)`; `0` for `0`. -/
def cont : Proc → Proc
  | nil => nil
  | par P _ => P
  | nu _ P => P
  | out _ _ P => P
  | inp _ _ P => P
  | rep _ _ P => P
  | inl _ P => P
  | inr _ P => P
  | case _ P _ => P

/-- The second continuation: `Q` of `P ∣ Q` and of `x.case(P, Q)`; `0`
for the others. -/
def cont₂ : Proc → Proc
  | par _ Q => Q
  | case _ _ Q => Q
  | _ => nil

end Proc

/-! ## Moves -/

/-- **A move**: a rule of CPT Fig. 2, or the closure under `≡`. -/
inductive Move where
  /-- T1L on the linear hypothesis `x:1`. -/
  | oneL (x : Name)
  /-- T1R, at `Γ; · ⊢ 0 :: z:1`. -/
  | oneR
  /-- T⊗L on the linear hypothesis `x:A⊗B`; the process is `x(y).P`. -/
  | tensorL (x : Name) (A B : Form)
  /-- T⊗R at `z:A⊗B`, with `Δ` the linear zone of the premise for `A`;
  the process is `(νy)z⟨y⟩.(P ∣ Q)`. -/
  | tensorR (A B : Form) (Δ : List Hyp)
  /-- T⊸L on the linear hypothesis `x:A⊸B`, with `Δ` the linear zone of
  the premise for `A`; the process is `(νy)x⟨y⟩.(P ∣ Q)`. -/
  | lolliL (x : Name) (A B : Form) (Δ : List Hyp)
  /-- T⊸R at `z:A⊸B`; the process is `z(y).P`. -/
  | lolliR (A B : Form)
  /-- Tcut on `A`, with `Δ` the linear zone of the premise that provides
  `A`; the process is `(νx)(P ∣ Q)`. -/
  | cut (A : Form) (Δ : List Hyp)
  /-- Tcut! on `A`; the process is `(νu)(!u(y).P ∣ Q)`. -/
  | cutU (A : Form)
  /-- Tcopy of `u:A`; the process is `(νy)u⟨y⟩.P`, with `u:A` in the
  unrestricted zone. -/
  | copy (A : Form)
  /-- T!L on the linear hypothesis `x:!A`, which becomes `u:A`
  unrestricted; the premise's process is the conclusion's with `x`
  renamed `u`. -/
  | bangL (x u : Name) (A : Form)
  /-- T!R at `z:!A`; the process is `!z(y).Q`. -/
  | bangR (A : Form)
  /-- T⊕L on the linear hypothesis `x:A⊕B`; the process is
  `x.case(P, Q)`. -/
  | plusL (x : Name) (A B : Form)
  /-- T&L2 on the linear hypothesis `x:A&B`; the process is `x.inr; P`. -/
  | withL₂ (x : Name) (A B : Form)
  /-- T&R at `z:A&B`; the process is `z.case(P, Q)`. -/
  | withR (A B : Form)
  /-- T&L1 on the linear hypothesis `x:A&B`; the process is `x.inl; P`. -/
  | withL₁ (x : Name) (A B : Form)
  /-- T⊕R1 at `z:A⊕B`; the process is `z.inl; P`. -/
  | plusR₁ (A B : Form)
  /-- T⊕R2 at `z:A⊕B`; the process is `z.inr; P`. -/
  | plusR₂ (A B : Form)
  /-- Typing modulo `≡` (p. 6): the premise's process is `Q`, and `c` is a
  certificate of `Q ≡ P`, `P` the judgment's process. -/
  | equiv (Q : Proc) (c : SCc)
  deriving DecidableEq, Repr, Lean.ToExpr

/-- What a move asks of a judgment, what it leaves, and what to say when it
does not apply. -/
structure Rule where
  /-- The side conditions hold. -/
  ok : Bool
  /-- The premises. -/
  prems : List PJ
  /-- What to say when they do not. -/
  why : String

/-- All hold. -/
def allOk : List Bool → Bool
  | [] => true
  | b :: l => b && allOk l

/-- The message of the first condition that fails. -/
def firstFail : List (Bool × String) → String
  | [] => ""
  | (b, s) :: l => if b then firstFail l else s

theorem allOk_cons {b : Bool} {l : List Bool} (hb : b = true)
    (hl : allOk l = true) : allOk (b :: l) = true := by
  simp [allOk, hb, hl]

theorem allOk_nil : allOk [] = true := rfl

/-- The condition that the names of a judgment are distinct (D1). -/
abbrev ndC (r : String) (j : PJ) : Bool × String :=
  (decide j.names.Nodup, r ++ ": the names of the judgment are not distinct")

/-- **The conditions of a move at a judgment**, in the order in which they
are reported: the form of the process, the type provided, the hypothesis,
the division of the zone, the fresh name, the distinct names. -/
def Move.conds (j : PJ) : Move → List (Bool × String)
  | .oneL x =>
      [(decide ((x, 𝟏) ∈ j.lin), "T1L: the hypothesis x:1 is not in the linear zone"),
       ndC "T1L" j]
  | .oneR =>
      [(decide (j.proc = .nil), "T1R: the process is not 0"),
       (decide (j.goal = 𝟏), "T1R: the type provided is not 1"),
       (decide (j.lin = []), "T1R: the linear zone is not empty"),
       ndC "T1R" j]
  | .tensorL x A B =>
      [(decide (j.proc = .inp x j.proc.headName j.proc.cont),
          "T⊗L: the process is not an input x(y).P on the move's name x"),
       (decide ((x, A ⊗ B) ∈ j.lin), "T⊗L: the hypothesis x:A ⊗ B is not in the linear zone"),
       ndC "T⊗L" j]
  | .tensorR A B Δ =>
      [(decide (j.proc = .nu j.proc.headName (.out j.chan j.proc.headName
          (.par j.proc.cont.cont.cont j.proc.cont.cont.cont₂))),
          "T⊗R: the process is not (νy)z⟨y⟩.(P ∣ Q), z the channel provided"),
       (decide (j.goal = A ⊗ B), "T⊗R: the type provided is not this tensor"),
       (Zone.subAll j.lin Δ, "T⊗R: the zone named for the first premise is not part of the linear zone"),
       (decide (j.proc.headName ∉ j.names), "T⊗R: the name sent is not fresh"),
       ndC "T⊗R" j]
  | .lolliL x A B Δ =>
      [(decide (j.proc = .nu j.proc.headName (.out x j.proc.headName
          (.par j.proc.cont.cont.cont j.proc.cont.cont.cont₂))),
          "T⊸L: the process is not (νy)x⟨y⟩.(P ∣ Q) on the move's name x"),
       (decide ((x, A ⊸ B) ∈ j.lin), "T⊸L: the hypothesis x:A ⊸ B is not in the linear zone"),
       (Zone.subAll (Zone.erase j.lin (x, A ⊸ B)) Δ,
          "T⊸L: the zone named for the first premise is not part of the rest of the linear zone"),
       (decide (j.proc.headName ∉ j.names), "T⊸L: the name sent is not fresh"),
       ndC "T⊸L" j]
  | .lolliR A B =>
      [(decide (j.proc = .inp j.chan j.proc.headName j.proc.cont),
          "T⊸R: the process is not an input z(y).P on the channel provided"),
       (decide (j.goal = A ⊸ B), "T⊸R: the type provided is not this implication"),
       ndC "T⊸R" j]
  | .cut _ Δ =>
      [(decide (j.proc = .nu j.proc.headName (.par j.proc.cont.cont j.proc.cont.cont₂)),
          "Tcut: the process is not (νx)(P ∣ Q)"),
       (Zone.subAll j.lin Δ, "Tcut: the zone named for the first premise is not part of the linear zone"),
       (decide (j.proc.headName ∉ j.names), "Tcut: the name cut is not fresh"),
       ndC "Tcut" j]
  | .cutU _ =>
      [(decide (j.proc = .nu j.proc.headName (.par (.rep j.proc.headName
          j.proc.cont.cont.headName j.proc.cont.cont.cont) j.proc.cont.cont₂)),
          "Tcut!: the process is not (νu)(!u(y).P ∣ Q)"),
       (decide (j.proc.headName ∉ j.names), "Tcut!: the name cut is not fresh"),
       ndC "Tcut!" j]
  | .copy A =>
      [(decide (j.proc = .nu j.proc.headName (.out j.proc.cont.headSubj j.proc.headName
          j.proc.cont.cont)), "Tcopy: the process is not (νy)u⟨y⟩.P"),
       (decide ((j.proc.cont.headSubj, A) ∈ j.unr),
          "Tcopy: the hypothesis u:A is not in the unrestricted zone"),
       (decide (j.proc.headName ∉ j.names), "Tcopy: the name sent is not fresh"),
       ndC "Tcopy" j]
  | .bangL x u A =>
      [(decide ((x, !A) ∈ j.lin), "T!L: the hypothesis x:!A is not in the linear zone"),
       (decide (x ∉ (j.proc.rename u x).bn), "T!L: the name x is bound in the process"),
       (decide (j.proc = (j.proc.rename u x).rename x u),
          "T!L: the process is not P{x/u} for the P it gives back"),
       ndC "T!L" j]
  | .bangR A =>
      [(decide (j.proc = .rep j.chan j.proc.headName j.proc.cont),
          "T!R: the process is not !z(y).Q on the channel provided"),
       (decide (j.goal = !A), "T!R: the type provided is not this formula"),
       (decide (j.lin = []), "T!R: the linear zone is not empty"),
       ndC "T!R" j]
  | .plusL x A B =>
      [(decide (j.proc = .case x j.proc.cont j.proc.cont₂),
          "T⊕L: the process is not x.case(P, Q) on the move's name x"),
       (decide ((x, A ⊕ B) ∈ j.lin), "T⊕L: the hypothesis x:A ⊕ B is not in the linear zone"),
       ndC "T⊕L" j]
  | .withL₂ x A B =>
      [(decide (j.proc = .inr x j.proc.cont),
          "T&L2: the process is not x.inr; P on the move's name x"),
       (decide ((x, A & B) ∈ j.lin), "T&L2: the hypothesis x:A & B is not in the linear zone"),
       ndC "T&L2" j]
  | .withR A B =>
      [(decide (j.proc = .case j.chan j.proc.cont j.proc.cont₂),
          "T&R: the process is not z.case(P, Q) on the channel provided"),
       (decide (j.goal = A & B), "T&R: the type provided is not this formula"),
       ndC "T&R" j]
  | .withL₁ x A B =>
      [(decide (j.proc = .inl x j.proc.cont),
          "T&L1: the process is not x.inl; P on the move's name x"),
       (decide ((x, A & B) ∈ j.lin), "T&L1: the hypothesis x:A & B is not in the linear zone"),
       ndC "T&L1" j]
  | .plusR₁ A B =>
      [(decide (j.proc = .inl j.chan j.proc.cont),
          "T⊕R1: the process is not z.inl; P on the channel provided"),
       (decide (j.goal = (A ⊕ B)), "T⊕R1: the type provided is not this formula"),
       ndC "T⊕R1" j]
  | .plusR₂ A B =>
      [(decide (j.proc = .inr j.chan j.proc.cont),
          "T⊕R2: the process is not z.inr; P on the channel provided"),
       (decide (j.goal = (A ⊕ B)), "T⊕R2: the type provided is not this formula"),
       ndC "T⊕R2" j]
  | .equiv Q c =>
      [(decide (c.check = some (Q, j.proc)),
          "≡: the certificate does not prove Q ≡ P, P the judgment's process")]

/-- **The premises of a move at a judgment.** -/
def Move.prems (j : PJ) : Move → List PJ
  | .oneL x => [⟨j.unr, Zone.erase j.lin (x, 𝟏), j.proc, j.chan, j.goal⟩]
  | .oneR => []
  | .tensorL x A B =>
      [⟨j.unr, (j.proc.headName, A) :: (x, B) :: Zone.erase j.lin (x, A ⊗ B), j.proc.cont,
        j.chan, j.goal⟩]
  | .tensorR A B Δ =>
      [⟨j.unr, Δ, j.proc.cont.cont.cont, j.proc.headName, A⟩,
       ⟨j.unr, Zone.sub j.lin Δ, j.proc.cont.cont.cont₂, j.chan, B⟩]
  | .lolliL x A B Δ =>
      [⟨j.unr, Δ, j.proc.cont.cont.cont, j.proc.headName, A⟩,
       ⟨j.unr, (x, B) :: Zone.sub (Zone.erase j.lin (x, A ⊸ B)) Δ, j.proc.cont.cont.cont₂,
        j.chan, j.goal⟩]
  | .lolliR A B => [⟨j.unr, (j.proc.headName, A) :: j.lin, j.proc.cont, j.chan, B⟩]
  | .cut A Δ =>
      [⟨j.unr, Δ, j.proc.cont.cont, j.proc.headName, A⟩,
       ⟨j.unr, (j.proc.headName, A) :: Zone.sub j.lin Δ, j.proc.cont.cont₂, j.chan, j.goal⟩]
  | .cutU A =>
      [⟨j.unr, [], j.proc.cont.cont.cont, j.proc.cont.cont.headName, A⟩,
       ⟨(j.proc.headName, A) :: j.unr, j.lin, j.proc.cont.cont₂, j.chan, j.goal⟩]
  | .copy A => [⟨j.unr, (j.proc.headName, A) :: j.lin, j.proc.cont.cont, j.chan, j.goal⟩]
  | .bangL x u A =>
      [⟨(u, A) :: j.unr, Zone.erase j.lin (x, !A), j.proc.rename u x, j.chan, j.goal⟩]
  | .bangR A => [⟨j.unr, [], j.proc.cont, j.proc.headName, A⟩]
  | .plusL x A B =>
      [⟨j.unr, (x, A) :: Zone.erase j.lin (x, A ⊕ B), j.proc.cont, j.chan, j.goal⟩,
       ⟨j.unr, (x, B) :: Zone.erase j.lin (x, A ⊕ B), j.proc.cont₂, j.chan, j.goal⟩]
  | .withL₂ x A B => [⟨j.unr, (x, B) :: Zone.erase j.lin (x, A & B), j.proc.cont, j.chan, j.goal⟩]
  | .withR A B => [⟨j.unr, j.lin, j.proc.cont, j.chan, A⟩, ⟨j.unr, j.lin, j.proc.cont₂, j.chan, B⟩]
  | .withL₁ x A B => [⟨j.unr, (x, A) :: Zone.erase j.lin (x, A & B), j.proc.cont, j.chan, j.goal⟩]
  | .plusR₁ A _ => [⟨j.unr, j.lin, j.proc.cont, j.chan, A⟩]
  | .plusR₂ _ B => [⟨j.unr, j.lin, j.proc.cont, j.chan, B⟩]
  | .equiv Q _ => [⟨j.unr, j.lin, Q, j.chan, j.goal⟩]

/-- **The rule of a move at a judgment.** -/
def Move.rule (j : PJ) (m : Move) : Rule :=
  ⟨allOk ((m.conds j).map (·.1)), m.prems j, firstFail (m.conds j)⟩

/-- **One step**: the premises of the move at the judgment, or why it does
not apply. -/
def step (m : Move) (j : PJ) : Except String (List PJ) :=
  if (m.rule j).ok then .ok (m.rule j).prems else .error (m.rule j).why

/-- **πDILL as a proof system.** -/
abbrev S : ProofSystem where
  Judg := PJ
  Move := Move
  step := step

theorem step_of {m : Move} {j : PJ} (h : (m.rule j).ok = true) :
    S.step m j = .ok (m.rule j).prems := by
  show step m j = _
  simp [step, h]

theorem step_ok {m : Move} {j : PJ} {ps : List PJ} (h : S.step m j = .ok ps) :
    (m.rule j).ok = true ∧ ps = (m.rule j).prems := by
  have h' : step m j = .ok ps := h
  unfold step at h'
  split at h'
  · next hok => exact ⟨hok, (Except.ok.inj h').symm⟩
  · cases h'

/-! ## S1 -/

/-- A typing at a judgment whose process, channel and type are equal to
another's, as a typing at the other. -/
def recast {Γ Ξ : List Hyp} {P P' : Proc} {z z' : Name} {C C' : Form} (hp : P = P')
    (hz : z = z') (hc : C = C') (t : Typ ⟨Γ, Ξ, P', z', C'⟩) : Typ ⟨Γ, Ξ, P, z, C⟩ := by
  subst hp hz hc
  exact t

/-- **S1.  The soundness of the moves**: each move that applies is a rule
of the type system, applied to the typings of its premises. -/
def step_sound : S.SoundT Typ := fun m j _ h e => by
  have hok : allOk ((m.conds j).map (·.1)) = true := (step_ok h).1
  have e' : Each Typ (m.rule j).prems := (step_ok h).2 ▸ e
  obtain ⟨Γ, Ξ, P, z, C⟩ := j
  cases m with
  | oneL x =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact .oneL x _ (Zone.perm_cons_erase hok.1) hok.2 e'.1
  | oneR =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp := hok.1
    have hc := hok.2.1
    have hl := hok.2.2.1
    have hnd := hok.2.2.2
    subst hp hc hl
    exact .oneR hnd
  | tensorL x A B =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp := hok.1
    have hm := hok.2.1
    have hnd := hok.2.2
    exact recast hp rfl rfl (.tensorL x _ A B _ (Zone.perm_cons_erase hm) hnd e'.1)
  | tensorR A B Δ =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp := hok.1
    have hc := hok.2.1
    have hs := hok.2.2.1
    have hf := hok.2.2.2.1
    have hnd := hok.2.2.2.2
    exact recast hp rfl hc (.tensorR Δ _ (Zone.subAll_iff.1 hs) hnd hf e'.1 e'.2.1)
  | lolliL x A B Δ =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp := hok.1
    have hm := hok.2.1
    have hs := hok.2.2.1
    have hf := hok.2.2.2.1
    have hnd := hok.2.2.2.2
    exact recast hp rfl rfl (.lolliL x _ A B Δ _
      ((Zone.perm_cons_erase hm).trans ((Zone.subAll_iff.1 hs).cons _)) hnd hf e'.1 e'.2.1)
  | lolliR A B =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp := hok.1
    have hc := hok.2.1
    have hnd := hok.2.2
    exact recast hp rfl hc (.lolliR hnd e'.1)
  | cut A Δ =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp := hok.1
    have hs := hok.2.1
    have hf := hok.2.2.1
    have hnd := hok.2.2.2
    exact recast hp rfl rfl (.cut _ A Δ _ (Zone.subAll_iff.1 hs) hnd hf e'.1 e'.2.1)
  | cutU A =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp := hok.1
    have hf := hok.2.1
    have hnd := hok.2.2
    exact recast hp rfl rfl (.cutU _ _ A hnd hf e'.1 e'.2.1)
  | copy A =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp := hok.1
    have hm := hok.2.1
    have hf := hok.2.2.1
    have hnd := hok.2.2.2
    exact recast hp rfl rfl (.copy _ _ A hm hnd hf e'.1)
  | bangL x u A =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hm := hok.1
    have hb := hok.2.1
    have hr := hok.2.2.1
    have hnd := hok.2.2.2
    exact .bangL x u A _ (Zone.perm_cons_erase hm) hb hr hnd e'.1
  | bangR A =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp := hok.1
    have hc := hok.2.1
    have hl := hok.2.2.1
    have hnd := hok.2.2.2
    subst hl
    exact recast hp rfl hc (.bangR hnd e'.1)
  | plusL x A B =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp := hok.1
    have hm := hok.2.1
    have hnd := hok.2.2
    exact recast hp rfl rfl (.plusL x A B _ (Zone.perm_cons_erase hm) hnd e'.1 e'.2.1)
  | withL₂ x A B =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp := hok.1
    have hm := hok.2.1
    have hnd := hok.2.2
    exact recast hp rfl rfl (.withL₂ x A B _ (Zone.perm_cons_erase hm) hnd e'.1)
  | withR A B =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp := hok.1
    have hc := hok.2.1
    have hnd := hok.2.2
    exact recast hp rfl hc (.withR hnd e'.1 e'.2.1)
  | withL₁ x A B =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp := hok.1
    have hm := hok.2.1
    have hnd := hok.2.2
    exact recast hp rfl rfl (.withL₁ x A B _ (Zone.perm_cons_erase hm) hnd e'.1)
  | plusR₁ A B =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp := hok.1
    have hc := hok.2.1
    have hnd := hok.2.2
    exact recast hp rfl hc (.plusR₁ hnd e'.1)
  | plusR₂ A B =>
    simp only [Move.conds, ndC, List.map, allOk, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hp := hok.1
    have hc := hok.2.1
    have hnd := hok.2.2
    exact recast hp rfl hc (.plusR₂ hnd e'.1)
  | equiv Q c =>
    simp only [Move.conds, List.map, allOk, Bool.and_true, decide_eq_true_eq] at hok
    exact .equiv (SCc.check_sound hok) e'.1

/-- **The map out**: a derivation of the proof system, as a typing. -/
def famOfDer {j : PJ} (d : Der S j) : Typ j := Der.mapOut step_sound d

theorem step_sound_derivable : S.Sound (fun j => Nonempty (Typ j)) := step_sound.nonempty

/-! ## Renaming back: what S2 needs of T!L -/

theorem sub_self (x n : Name) : Proc.sub x x n = n := by
  unfold Proc.sub; split <;> simp_all

theorem sub_ne {x u a : Name} (h : a ≠ u) : Proc.sub x u a = a := by
  unfold Proc.sub; simp [h]

theorem sub_cancel {x u a : Name} (h : a ≠ x) : Proc.sub u x (Proc.sub x u a) = a := by
  unfold Proc.sub
  by_cases ha : a = u
  · subst ha; simp
  · simp [ha, h]

/-- `P{x/x}` is `P`. -/
theorem rename_self (x : Name) (P : Proc) : P.rename x x = P := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => simp [rename, ihP, ihQ]
  | nu w P ih => simp [rename, ih]
  | out a b P ih => simp [rename, sub_self, ih]
  | inp a w P ih => simp [rename, sub_self, ih]
  | rep a w P ih => simp [rename, sub_self, ih]
  | inl a P ih => simp [rename, sub_self, ih]
  | inr a P ih => simp [rename, sub_self, ih]
  | case a P Q ihP ihQ => simp [rename, sub_self, ihP, ihQ]

/-- A renaming of a name that is not free changes nothing. -/
theorem rename_fresh {x u : Name} {P : Proc} (h : u ∉ P.fn) : P.rename x u = P := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ =>
    simp only [fn, List.mem_append, not_or] at h
    simp [rename, ihP h.1, ihQ h.2]
  | nu w P ih =>
    by_cases hw : w = u
    · simp [rename, hw]
    · have : u ∉ P.fn := fun hu => h (by simp [fn, List.mem_filter, hu, Ne.symm hw])
      simp [rename, hw, ih this]
  | out a b P ih =>
    simp only [fn, List.mem_cons, not_or] at h
    simp [rename, sub_ne (Ne.symm h.1), sub_ne (Ne.symm h.2.1), ih h.2.2]
  | inp a w P ih =>
    simp only [fn, List.mem_cons, not_or] at h
    by_cases hw : w = u
    · simp [rename, hw, sub_ne (Ne.symm h.1)]
    · have : u ∉ P.fn := fun hu => h.2 (by simp [List.mem_filter, hu, Ne.symm hw])
      simp [rename, hw, sub_ne (Ne.symm h.1), ih this]
  | rep a w P ih =>
    simp only [fn, List.mem_cons, not_or] at h
    by_cases hw : w = u
    · simp [rename, hw, sub_ne (Ne.symm h.1)]
    · have : u ∉ P.fn := fun hu => h.2 (by simp [List.mem_filter, hu, Ne.symm hw])
      simp [rename, hw, sub_ne (Ne.symm h.1), ih this]
  | inl a P ih =>
    simp only [fn, List.mem_cons, not_or] at h
    simp [rename, sub_ne (Ne.symm h.1), ih h.2]
  | inr a P ih =>
    simp only [fn, List.mem_cons, not_or] at h
    simp [rename, sub_ne (Ne.symm h.1), ih h.2]
  | case a P Q ihP ihQ =>
    simp only [fn, List.mem_cons, List.mem_append, not_or] at h
    simp [rename, sub_ne (Ne.symm h.1), ihP h.2.1, ihQ h.2.2]

/-- **Renaming back**: where `x` is neither free nor bound in `P`,
`P{x/u}{u/x}` is `P`. -/
theorem rename_cancel {x u : Name} {P : Proc} (hf : x ∉ P.fn) (hb : x ∉ P.bn) :
    (P.rename x u).rename u x = P := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ =>
    simp only [fn, bn, List.mem_append, not_or] at hf hb
    simp [rename, ihP hf.1 hb.1, ihQ hf.2 hb.2]
  | nu w P ih =>
    simp only [bn, List.mem_cons, not_or] at hb
    have hfP : x ∉ P.fn := fun hx => hf (by simp [fn, List.mem_filter, hx, hb.1])
    by_cases hw : w = u
    · simp [rename, hw, Ne.symm (hw ▸ hb.1), rename_fresh hfP]
    · simp [rename, hw, Ne.symm hb.1, ih hfP hb.2]
  | out a b P ih =>
    simp only [fn, List.mem_cons, not_or] at hf
    simp only [bn] at hb
    simp [rename, sub_cancel (Ne.symm hf.1), sub_cancel (Ne.symm hf.2.1), ih hf.2.2 hb]
  | inp a w P ih =>
    simp only [fn, List.mem_cons, not_or] at hf
    simp only [bn, List.mem_cons, not_or] at hb
    have hfP : x ∉ P.fn := fun hx => hf.2 (by simp [List.mem_filter, hx, hb.1])
    by_cases hw : w = u
    · simp [rename, hw, Ne.symm (hw ▸ hb.1), sub_cancel (Ne.symm hf.1), rename_fresh hfP]
    · simp [rename, hw, Ne.symm hb.1, sub_cancel (Ne.symm hf.1), ih hfP hb.2]
  | rep a w P ih =>
    simp only [fn, List.mem_cons, not_or] at hf
    simp only [bn, List.mem_cons, not_or] at hb
    have hfP : x ∉ P.fn := fun hx => hf.2 (by simp [List.mem_filter, hx, hb.1])
    by_cases hw : w = u
    · simp [rename, hw, Ne.symm (hw ▸ hb.1), sub_cancel (Ne.symm hf.1), rename_fresh hfP]
    · simp [rename, hw, Ne.symm hb.1, sub_cancel (Ne.symm hf.1), ih hfP hb.2]
  | inl a P ih =>
    simp only [fn, List.mem_cons, not_or] at hf
    simp only [bn] at hb
    simp [rename, sub_cancel (Ne.symm hf.1), ih hf.2 hb]
  | inr a P ih =>
    simp only [fn, List.mem_cons, not_or] at hf
    simp only [bn] at hb
    simp [rename, sub_cancel (Ne.symm hf.1), ih hf.2 hb]
  | case a P Q ihP ihQ =>
    simp only [fn, List.mem_cons, List.mem_append, not_or] at hf
    simp only [bn, List.mem_append, not_or] at hb
    simp [rename, sub_cancel (Ne.symm hf.1), ihP hf.2.1 hb.1, ihQ hf.2.2 hb.2]

/-! ## Names under a permutation of the linear zone -/

theorem names_perm {Γ Ξ Ξ' : List Hyp} {P P' : Proc} {z : Name} {C C' : Form}
    (e : Ξ.Perm Ξ') : (PJ.mk Γ Ξ P z C).names.Perm (PJ.mk Γ Ξ' P' z C').names := by
  unfold PJ.names
  exact ((e.map _).append_left _).append_right _

theorem nodup_perm {Γ Ξ Ξ' : List Hyp} {P P' : Proc} {z : Name} {C C' : Form}
    (e : Ξ.Perm Ξ') (w : (PJ.mk Γ Ξ P z C).names.Nodup) :
    (PJ.mk Γ Ξ' P' z C').names.Nodup :=
  (names_perm e).nodup_iff.1 w

theorem fresh_perm {Γ Ξ Ξ' : List Hyp} {P P' : Proc} {z y : Name} {C C' : Form}
    (e : Ξ.Perm Ξ') (h : y ∉ (PJ.mk Γ Ξ P z C).names) : y ∉ (PJ.mk Γ Ξ' P' z C').names :=
  fun hy => h ((names_perm (P := P) (C := C) e).mem_iff.2 hy)

/-- The name of a linear hypothesis taken out is no other name of the
judgment. -/
theorem not_mem_rest {Γ Ξ Δ : List Hyp} {P : Proc} {x z : Name} {C : Form} {B : Form}
    (h : Ξ.Perm ((x, B) :: Δ)) (w : (PJ.mk Γ Ξ P z C).names.Nodup) :
    x ∉ Γ.map (·.1) ++ Δ.map (·.1) ++ [z] := by
  have h' : (Ξ.map (·.1)).Perm (x :: Δ.map (·.1)) := by simpa using h.map (·.1)
  have hp : (Γ.map (·.1) ++ Ξ.map (·.1) ++ [z]).Perm
      (x :: (Γ.map (·.1) ++ Δ.map (·.1) ++ [z])) := by zperm_count [h']
  exact (List.nodup_cons.1 (hp.nodup_iff.1 w)).1

/-! ## S2 -/

/-- **S2**, the statement: every typing is a derivation of the proof
system. -/
def FamToDer : Prop := ∀ j : PJ, Typ j → Nonempty (Der S j)

/-- S2, for every permutation of the linear zone: the move's premises are
those of the rule up to a permutation, so the induction carries one. -/
theorem famToDer_perm {j : PJ} (d : Typ j) :
    ∀ Ξ' : List Hyp, j.lin.Perm Ξ' → Nonempty (Der S ⟨j.unr, Ξ', j.proc, j.chan, j.goal⟩) := by
  induction d with
  | oneL x Δ h w _ ih =>
    intro Ξ' e
    have hm : (x, 𝟏) ∈ Ξ' := (e.symm.trans h).mem_iff.2 (List.mem_cons_self ..)
    have hr := Zone.perm_erase_of_cons (e.symm.trans h)
    obtain ⟨d⟩ := ih _ hr.symm
    exact ⟨.node (.oneL x) _ (step_of (by exact (allOk_cons (decide_eq_true hm)
      (allOk_cons (decide_eq_true (nodup_perm e w)) allOk_nil)))) (.cons d .nil)⟩
  | oneR w =>
    intro Ξ' e
    have : Ξ' = [] := Zone.perm_nil_eq e.symm
    subst this
    exact ⟨.node .oneR _ (step_of (by simp only [Move.rule, Move.conds, ndC, List.map, allOk,
      decide_true, Bool.true_and, Bool.and_true, decide_eq_true_eq]; exact w)) .nil⟩
  | tensorL x y A B Δ h w _ ih =>
    intro Ξ' e
    have hm : (x, A ⊗ B) ∈ Ξ' := (e.symm.trans h).mem_iff.2 (List.mem_cons_self ..)
    have hr := Zone.perm_erase_of_cons (e.symm.trans h)
    obtain ⟨d⟩ := ih _ ((hr.symm.cons _).cons _)
    exact ⟨.node (.tensorL x A B) _ (step_of (by exact (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true hm)
      (allOk_cons (decide_eq_true (nodup_perm e w)) allOk_nil))))) (.cons d .nil)⟩
  | tensorR Δ Δ' h w fr _ _ ih₁ ih₂ =>
    intro Ξ' e
    have hΞ := e.symm.trans h
    have hΔ := Zone.sub_perm hΞ
    obtain ⟨d₁⟩ := ih₁ Δ (.refl _)
    obtain ⟨d₂⟩ := ih₂ _ hΔ.symm
    have hs := Zone.subAll_iff.2 (hΞ.trans (hΔ.symm.append_left Δ))
    exact ⟨.node (.tensorR _ _ Δ) _ (step_of (by exact (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true rfl) (allOk_cons hs
      (allOk_cons (decide_eq_true (fresh_perm e fr))
      (allOk_cons (decide_eq_true (nodup_perm e w)) allOk_nil)))))))
      (.cons d₁ (.cons d₂ .nil))⟩
  | lolliL x y A B Δ Δ' h w fr _ _ ih₁ ih₂ =>
    intro Ξ' e
    have hm : (x, A ⊸ B) ∈ Ξ' := (e.symm.trans h).mem_iff.2 (List.mem_cons_self ..)
    have hr := Zone.perm_erase_of_cons (e.symm.trans h)
    have hΔ := Zone.sub_perm hr
    obtain ⟨d₁⟩ := ih₁ Δ (.refl _)
    obtain ⟨d₂⟩ := ih₂ _ (hΔ.symm.cons _)
    have hs := Zone.subAll_iff.2 (hr.trans (hΔ.symm.append_left Δ))
    exact ⟨.node (.lolliL x A B Δ) _ (step_of (by exact (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true hm) (allOk_cons hs
      (allOk_cons (decide_eq_true (fresh_perm e fr))
      (allOk_cons (decide_eq_true (nodup_perm e w)) allOk_nil)))))))
      (.cons d₁ (.cons d₂ .nil))⟩
  | lolliR w _ ih =>
    intro Ξ' e
    obtain ⟨d⟩ := ih _ (e.cons _)
    exact ⟨.node (.lolliR _ _) _ (step_of (by exact (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true (nodup_perm e w)) allOk_nil))))) (.cons d .nil)⟩
  | cut x A Δ Δ' h w fr _ _ ih₁ ih₂ =>
    intro Ξ' e
    have hΞ := e.symm.trans h
    have hΔ := Zone.sub_perm hΞ
    obtain ⟨d₁⟩ := ih₁ Δ (.refl _)
    obtain ⟨d₂⟩ := ih₂ _ (hΔ.symm.cons _)
    have hs := Zone.subAll_iff.2 (hΞ.trans (hΔ.symm.append_left Δ))
    exact ⟨.node (.cut A Δ) _ (step_of (by exact (allOk_cons (decide_eq_true rfl)
      (allOk_cons hs (allOk_cons (decide_eq_true (fresh_perm e fr))
      (allOk_cons (decide_eq_true (nodup_perm e w)) allOk_nil))))))
      (.cons d₁ (.cons d₂ .nil))⟩
  | cutU u y A w fr _ _ ih₁ ih₂ =>
    intro Ξ' e
    obtain ⟨d₁⟩ := ih₁ [] (.refl _)
    obtain ⟨d₂⟩ := ih₂ _ e
    exact ⟨.node (.cutU A) _ (step_of (by exact (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true (fresh_perm e fr))
      (allOk_cons (decide_eq_true (nodup_perm e w)) allOk_nil)))))
      (.cons d₁ (.cons d₂ .nil))⟩
  | copy u y A hΓ w fr _ ih =>
    intro Ξ' e
    obtain ⟨d⟩ := ih _ (e.cons _)
    exact ⟨.node (.copy A) _ (step_of (by exact (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true hΓ) (allOk_cons (decide_eq_true (fresh_perm e fr))
      (allOk_cons (decide_eq_true (nodup_perm e w)) allOk_nil)))))) (.cons d .nil)⟩
  | @bangL Γ Ξ P P' z C x u A Δ h hb hr w d ih =>
    intro Ξ' e
    subst hr
    have hcancel : (P.rename x u).rename u x = P := by
      by_cases hxu : x = u
      · subst hxu; rw [rename_self, rename_self]
      · refine rename_cancel (fun hx => ?_) hb
        have hn := fnDeclared _ d x hx
        simp only [PJ.names, List.map_cons, List.cons_append, List.mem_cons] at hn
        rcases hn with hn | hn
        · exact hxu hn
        · exact not_mem_rest h w hn
    have hm : (x, !A) ∈ Ξ' := (e.symm.trans h).mem_iff.2 (List.mem_cons_self ..)
    have hrest := Zone.perm_erase_of_cons (e.symm.trans h)
    obtain ⟨d'⟩ := ih _ hrest.symm
    have hb' : x ∉ ((P.rename x u).rename u x).bn := by rw [hcancel]; exact hb
    have hr' : P.rename x u = ((P.rename x u).rename u x).rename x u := by rw [hcancel]
    have d'' : Der S ⟨(u, A) :: Γ, Zone.erase Ξ' (x, !A), (P.rename x u).rename u x, z, C⟩ :=
      by rw [hcancel]; exact d'
    exact ⟨.node (.bangL x u A) _ (step_of (by exact (allOk_cons (decide_eq_true hm)
      (allOk_cons (decide_eq_true hb') (allOk_cons (decide_eq_true hr')
      (allOk_cons (decide_eq_true (nodup_perm e w)) allOk_nil)))))) (.cons d'' .nil)⟩
  | bangR w _ ih =>
    intro Ξ' e
    have : Ξ' = [] := Zone.perm_nil_eq e.symm
    subst this
    obtain ⟨d⟩ := ih [] (.refl _)
    exact ⟨.node (.bangR _) _ (step_of (by
      simp only [Move.rule, Move.conds, ndC, List.map, allOk, decide_true, Bool.true_and,
        Bool.and_true]
      exact Bool.and_eq_true_iff.2 ⟨decide_eq_true rfl, decide_eq_true w⟩)) (.cons d .nil)⟩
  | plusL x A B Δ h w _ _ ih₁ ih₂ =>
    intro Ξ' e
    have hm : (x, A ⊕ B) ∈ Ξ' := (e.symm.trans h).mem_iff.2 (List.mem_cons_self ..)
    have hr := Zone.perm_erase_of_cons (e.symm.trans h)
    obtain ⟨d₁⟩ := ih₁ _ (hr.symm.cons _)
    obtain ⟨d₂⟩ := ih₂ _ (hr.symm.cons _)
    exact ⟨.node (.plusL x A B) _ (step_of (by exact (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true hm)
      (allOk_cons (decide_eq_true (nodup_perm e w)) allOk_nil))))) (.cons d₁ (.cons d₂ .nil))⟩
  | withL₂ x A B Δ h w _ ih =>
    intro Ξ' e
    have hm : (x, A & B) ∈ Ξ' := (e.symm.trans h).mem_iff.2 (List.mem_cons_self ..)
    have hr := Zone.perm_erase_of_cons (e.symm.trans h)
    obtain ⟨d⟩ := ih _ (hr.symm.cons _)
    exact ⟨.node (.withL₂ x A B) _ (step_of (by exact (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true hm)
      (allOk_cons (decide_eq_true (nodup_perm e w)) allOk_nil))))) (.cons d .nil)⟩
  | withR w _ _ ih₁ ih₂ =>
    intro Ξ' e
    obtain ⟨d₁⟩ := ih₁ _ e
    obtain ⟨d₂⟩ := ih₂ _ e
    exact ⟨.node (.withR _ _) _ (step_of (by exact (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true (nodup_perm e w)) allOk_nil))))) (.cons d₁ (.cons d₂ .nil))⟩
  | withL₁ x A B Δ h w _ ih =>
    intro Ξ' e
    have hm : (x, A & B) ∈ Ξ' := (e.symm.trans h).mem_iff.2 (List.mem_cons_self ..)
    have hr := Zone.perm_erase_of_cons (e.symm.trans h)
    obtain ⟨d⟩ := ih _ (hr.symm.cons _)
    exact ⟨.node (.withL₁ x A B) _ (step_of (by exact (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true hm)
      (allOk_cons (decide_eq_true (nodup_perm e w)) allOk_nil))))) (.cons d .nil)⟩
  | plusR₁ w _ ih =>
    intro Ξ' e
    obtain ⟨d⟩ := ih _ e
    exact ⟨.node (.plusR₁ _ _) _ (step_of (by exact (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true (nodup_perm e w)) allOk_nil))))) (.cons d .nil)⟩
  | plusR₂ w _ ih =>
    intro Ξ' e
    obtain ⟨d⟩ := ih _ e
    exact ⟨.node (.plusR₂ _ _) _ (step_of (by exact (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true rfl)
      (allOk_cons (decide_eq_true (nodup_perm e w)) allOk_nil))))) (.cons d .nil)⟩
  | @equiv Γ Δ P Q z C hc _ ih =>
    intro Ξ' e
    obtain ⟨c, hcc⟩ := SCc.complete hc
    obtain ⟨d⟩ := ih _ e
    exact ⟨.node (.equiv Q c) _ (step_of (by exact (allOk_cons (decide_eq_true hcc) allOk_nil)))
      (.cons d .nil)⟩

/-- **S2**: `step` allows every instance of every rule. -/
theorem famToDer : FamToDer := fun _ d => famToDer_perm d _ (.refl _)

end PiDILL

#axioms_within_file [propext, Quot.sound]
