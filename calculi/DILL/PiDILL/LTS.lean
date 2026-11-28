/-
The labelled transition system of CPT Fig. 1 (p. 4), with Def. 2.4's
side conditions and the symmetric versions of (par), (com), (close), as
an auxiliary relation for G3 (`SubjectReduction`), brief 2-2.

Choices, where the source is loose (it works up to `≡α` throughout):

* (res) asks `y ∉ n(α)`, every name of the label, not only `fn(α)`.
* (in) and (rep) take the body up to `≡`: `x(z).P` may receive `y` and
  continue as `P₀{y/z}` for any `P₀ ≡ P` with `y` not bound in `P₀` (the
  renaming of `Proc.rename` avoids capture only so, U2).
* `Trans` is the raw relation `TransR` after `≡α` on the source: the
  transitions of a process are those of its α-variants.

Theory file: it ends with its bound on axioms.
-/
import PiDILL.Equivariance

namespace PiDILL

open DILL Proc

/-! ## Labels -/

/-- The labels of CPT Fig. 1: `τ`, `x⟨y⟩`, `(νy)x⟨y⟩`, `x(y)` (early: `y`
is the name received), `x.inl`/`x.inr` (selection, `sel x true/false`)
and their co-actions on a case offer (`bra x true/false`). -/
inductive Label where
  | tau
  | out (a b : Name)
  | bout (a b : Name)
  | inp (a b : Name)
  | sel (a : Name) (l : Bool)
  | bra (a : Name) (l : Bool)
  deriving DecidableEq, Repr

namespace Label

/-- All the names of a label. -/
def names : Label → List Name
  | tau => []
  | out a b => [a, b]
  | bout a b => [a, b]
  | inp a b => [a, b]
  | sel a _ => [a]
  | bra a _ => [a]

/-- The bound name of a bound output. -/
def bn : Label → List Name
  | bout _ b => [b]
  | _ => []

/-- The names of a label that must be free in the process that does it:
the subject, and the object of a free output. -/
def fnames : Label → List Name
  | tau => []
  | out a b => [a, b]
  | bout a _ => [a]
  | inp a _ => [a]
  | sel a _ => [a]
  | bra a _ => [a]

/-- The subject `s(α)`. -/
def subj : Label → Option Name
  | tau => none
  | out a _ | bout a _ | inp a _ | sel a _ | bra a _ => some a

def swap (c d : Name) : Label → Label
  | tau => tau
  | out a b => out (tr c d a) (tr c d b)
  | bout a b => bout (tr c d a) (tr c d b)
  | inp a b => inp (tr c d a) (tr c d b)
  | sel a l => sel (tr c d a) l
  | bra a l => bra (tr c d a) l

theorem swap_swap (c d : Name) (α : Label) : (α.swap c d).swap c d = α := by
  cases α <;> simp [swap, tr_tr]

theorem mem_names_swap (c d n : Name) (α : Label) :
    n ∈ (α.swap c d).names ↔ tr c d n ∈ α.names := by
  cases α <;> simp [swap, names, eq_tr_iff]

theorem mem_bn_swap (c d n : Name) (α : Label) : n ∈ (α.swap c d).bn ↔ tr c d n ∈ α.bn := by
  cases α <;> simp [swap, bn, eq_tr_iff]

theorem mem_fnames_swap (c d n : Name) (α : Label) :
    n ∈ (α.swap c d).fnames ↔ tr c d n ∈ α.fnames := by
  cases α <;> simp [swap, fnames, eq_tr_iff]

theorem fnames_sub {α : Label} {n : Name} (h : n ∈ α.fnames) : n ∈ α.names := by
  cases α <;> simp_all [fnames, names]

theorem bn_sub {α : Label} {n : Name} (h : n ∈ α.bn) : n ∈ α.names := by
  cases α <;> simp_all [bn, names]

theorem tr_fix {c d a : Name} (hc : c ≠ a) (hd : d ≠ a) : tr c d a = a :=
  tr_of_ne (Ne.symm hc) (Ne.symm hd)

theorem swap_of_not_mem {c d : Name} {α : Label} (hc : c ∉ α.names) (hd : d ∉ α.names) :
    α.swap c d = α := by
  cases α with
  | tau => rfl
  | out a b =>
    simp only [names, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc hd
    simp [swap, tr_fix hc.1 hd.1, tr_fix hc.2 hd.2]
  | bout a b =>
    simp only [names, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc hd
    simp [swap, tr_fix hc.1 hd.1, tr_fix hc.2 hd.2]
  | inp a b =>
    simp only [names, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc hd
    simp [swap, tr_fix hc.1 hd.1, tr_fix hc.2 hd.2]
  | sel a l =>
    simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hc hd
    simp [swap, tr_fix hc hd]
  | bra a l =>
    simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hc hd
    simp [swap, tr_fix hc hd]

end Label

/-- The pairs of labels that synchronise in (com). -/
inductive Sync : Label → Label → Prop where
  | out_inp (a b : Name) : Sync (.out a b) (.inp a b)
  | inp_out (a b : Name) : Sync (.inp a b) (.out a b)
  | sel_bra (a : Name) (l : Bool) : Sync (.sel a l) (.bra a l)
  | bra_sel (a : Name) (l : Bool) : Sync (.bra a l) (.sel a l)

theorem Sync.symm {α β : Label} (s : Sync α β) : Sync β α := by
  cases s
  · exact .inp_out _ _
  · exact .out_inp _ _
  · exact .bra_sel _ _
  · exact .sel_bra _ _

theorem Sync.swap {α β : Label} (s : Sync α β) (c d : Name) : Sync (α.swap c d) (β.swap c d) := by
  cases s
  · exact .out_inp _ _
  · exact .inp_out _ _
  · exact .sel_bra _ _
  · exact .bra_sel _ _

theorem Sync.bn_left {α β : Label} (s : Sync α β) : α.bn = [] := by cases s <;> rfl
theorem Sync.bn_right {α β : Label} (s : Sync α β) : β.bn = [] := by cases s <;> rfl

/-- Every name of a synchronising label is free in one of the two sides. -/
theorem Sync.names_sub {α β : Label} (s : Sync α β) {n : Name} :
    (n ∈ α.names → n ∈ α.fnames ∨ n ∈ β.fnames) ∧ (n ∈ β.names → n ∈ α.fnames ∨ n ∈ β.fnames) := by
  cases s <;> simp_all [Label.names, Label.fnames]

/-! ## The raw transition relation -/

/-- **The transitions of Fig. 1** on processes as they are written. -/
inductive TransR : Proc → Label → Proc → Prop where
  | out (x y : Name) (P : Proc) : TransR (.out x y P) (.out x y) P
  | inp (x z y : Name) {P P₀ : Proc} (e : P ≡ₛ P₀) (h : y ∉ P₀.bn) :
      TransR (.inp x z P) (.inp x y) (P₀.rename y z)
  | rep (x z y : Name) {P P₀ : Proc} (e : P ≡ₛ P₀) (h : y ∉ P₀.bn) :
      TransR (.rep x z P) (.inp x y) (.par (P₀.rename y z) (.rep x z P))
  | inl (x : Name) (P : Proc) : TransR (.inl x P) (.sel x true) P
  | inr (x : Name) (P : Proc) : TransR (.inr x P) (.sel x false) P
  | caseL (x : Name) (P Q : Proc) : TransR (.case x P Q) (.bra x true) P
  | caseR (x : Name) (P Q : Proc) : TransR (.case x P Q) (.bra x false) Q
  | res (y : Name) {P Q : Proc} {α : Label} (t : TransR P α Q) (h : y ∉ α.names) :
      TransR (.nu y P) α (.nu y Q)
  | opn (y : Name) {x : Name} {P Q : Proc} (t : TransR P (.out x y) Q) (h : x ≠ y) :
      TransR (.nu y P) (.bout x y) Q
  | parL {P P' : Proc} (Q : Proc) {α : Label} (t : TransR P α P') (h : ∀ n ∈ α.bn, n ∉ Q.fn) :
      TransR (.par P Q) α (.par P' Q)
  | parR (P : Proc) {Q Q' : Proc} {α : Label} (t : TransR Q α Q') (h : ∀ n ∈ α.bn, n ∉ P.fn) :
      TransR (.par P Q) α (.par P Q')
  | com {P P' Q Q' : Proc} {α β : Label} (t₁ : TransR P α P') (t₂ : TransR Q β Q')
      (s : Sync α β) : TransR (.par P Q) .tau (.par P' Q')
  | closeL {P P' Q Q' : Proc} {x y : Name} (t₁ : TransR P (.bout x y) P')
      (t₂ : TransR Q (.inp x y) Q') (h : y ∉ Q.fn) :
      TransR (.par P Q) .tau (.nu y (.par P' Q'))
  | closeR {P P' Q Q' : Proc} {x y : Name} (t₁ : TransR P (.inp x y) P')
      (t₂ : TransR Q (.bout x y) Q') (h : y ∉ P.fn) :
      TransR (.par P Q) .tau (.nu y (.par P' Q'))

/-- The transition relation is equivariant. -/
theorem TransR.swap {P Q : Proc} {α : Label} (t : TransR P α Q) (a b : Name) :
    TransR (P.swap a b) (α.swap a b) (Q.swap a b) := by
  induction t with
  | out x y P => exact .out _ _ _
  | inp x z y e h =>
    simp only [Proc.swap, Label.swap]; rw [swap_rename]
    exact .inp _ _ _ (e.swap a b) (by rw [mem_bn_swap, tr_tr]; exact h)
  | rep x z y e h =>
    simp only [Proc.swap, Label.swap]; rw [swap_rename]
    exact .rep _ _ _ (e.swap a b) (by rw [mem_bn_swap, tr_tr]; exact h)
  | inl x P => exact .inl _ _
  | inr x P => exact .inr _ _
  | caseL x P Q => exact .caseL _ _ _
  | caseR x P Q => exact .caseR _ _ _
  | res y t h ih => exact .res _ ih (by rw [Label.mem_names_swap, tr_tr]; exact h)
  | opn y t h ih =>
    simp only [Label.swap] at ih ⊢
    exact .opn _ ih (fun e => h (tr_inj e))
  | parL Q t h ih =>
    refine .parL _ ih (fun n hn => ?_)
    rw [Label.mem_bn_swap] at hn; rw [mem_fn_swap]; exact h _ hn
  | parR P t h ih =>
    refine .parR _ ih (fun n hn => ?_)
    rw [Label.mem_bn_swap] at hn; rw [mem_fn_swap]; exact h _ hn
  | com t₁ t₂ s ih₁ ih₂ => exact .com ih₁ ih₂ (s.swap a b)
  | closeL t₁ t₂ h ih₁ ih₂ =>
    exact .closeL ih₁ ih₂ (by rw [mem_fn_swap, tr_tr]; exact h)
  | closeR t₁ t₂ h ih₁ ih₂ =>
    exact .closeR ih₁ ih₂ (by rw [mem_fn_swap, tr_tr]; exact h)

/-- The subject (and a free output's object) is free; a bound output's
name is not. -/
theorem TransR.label_fn {P Q : Proc} {α : Label} (t : TransR P α Q) :
    (∀ n ∈ α.fnames, n ∈ P.fn) ∧ (∀ n ∈ α.bn, n ∉ P.fn) := by
  induction t with
  | out x y P => exact ⟨by simp [Label.fnames, fn], by simp [Label.bn]⟩
  | inp => exact ⟨by simp [Label.fnames, fn], by simp [Label.bn]⟩
  | rep => exact ⟨by simp [Label.fnames, fn], by simp [Label.bn]⟩
  | inl => exact ⟨by simp [Label.fnames, fn], by simp [Label.bn]⟩
  | inr => exact ⟨by simp [Label.fnames, fn], by simp [Label.bn]⟩
  | caseL => exact ⟨by simp [Label.fnames, fn], by simp [Label.bn]⟩
  | caseR => exact ⟨by simp [Label.fnames, fn], by simp [Label.bn]⟩
  | res y t h ih =>
    refine ⟨fun n hn => mem_fn_nu.2 ⟨ih.1 n hn, fun e => h (e ▸ Label.fnames_sub hn)⟩,
      fun n hn hm => ih.2 n hn (mem_fn_nu.1 hm).1⟩
  | opn y t h ih =>
    refine ⟨fun n hn => ?_, fun n hn hm => ?_⟩
    · simp only [Label.fnames, List.mem_singleton] at hn; subst hn
      exact mem_fn_nu.2 ⟨ih.1 _ (by simp [Label.fnames]), h⟩
    · simp only [Label.bn, List.mem_singleton] at hn; subst hn
      exact (mem_fn_nu.1 hm).2 rfl
  | parL Q t h ih =>
    refine ⟨fun n hn => by simp only [fn, List.mem_append]; exact .inl (ih.1 n hn),
      fun n hn hm => ?_⟩
    simp only [fn, List.mem_append] at hm
    rcases hm with hm | hm
    · exact ih.2 n hn hm
    · exact h n hn hm
  | parR P t h ih =>
    refine ⟨fun n hn => by simp only [fn, List.mem_append]; exact .inr (ih.1 n hn),
      fun n hn hm => ?_⟩
    simp only [fn, List.mem_append] at hm
    rcases hm with hm | hm
    · exact h n hn hm
    · exact ih.2 n hn hm
  | com => exact ⟨by simp [Label.fnames], by simp [Label.bn]⟩
  | closeL => exact ⟨by simp [Label.fnames], by simp [Label.bn]⟩
  | closeR => exact ⟨by simp [Label.fnames], by simp [Label.bn]⟩

/-- The free names after a transition are free before it or in the label. -/
theorem TransR.fn_sub {P Q : Proc} {α : Label} (t : TransR P α Q) :
    ∀ n ∈ Q.fn, n ∈ P.fn ∨ n ∈ α.names := by
  induction t with
  | out x y P => intro n hn; exact .inl (by simp [fn, hn])
  | inp x z y e h =>
    intro n hn
    rcases mem_fn_rename hn with e' | ⟨hm, hne⟩
    · exact .inr (by simp [Label.names, e'])
    · exact .inl (mem_fn_inp.2 (.inr (mem_fn_nu.2 ⟨(fn_scong e n).2 hm, hne⟩)))
  | rep x z y e h =>
    intro n hn
    simp only [fn, List.mem_append] at hn
    rcases hn with hn | hn
    · rcases mem_fn_rename hn with e' | ⟨hm, hne⟩
      · exact .inr (by simp [Label.names, e'])
      · exact .inl (mem_fn_rep.2 (.inr (mem_fn_nu.2 ⟨(fn_scong e n).2 hm, hne⟩)))
    · exact .inl hn
  | inl x P => intro n hn; exact .inl (by simp [fn, hn])
  | inr x P => intro n hn; exact .inl (by simp [fn, hn])
  | caseL x P Q => intro n hn; exact .inl (by simp [fn, hn])
  | caseR x P Q => intro n hn; exact .inl (by simp [fn, hn])
  | res y t h ih =>
    intro n hn
    rcases ih n (mem_fn_nu.1 hn).1 with hm | hm
    · exact .inl (mem_fn_nu.2 ⟨hm, (mem_fn_nu.1 hn).2⟩)
    · exact .inr hm
  | opn y t h ih =>
    intro n hn
    rcases ih n hn with hm | hm
    · by_cases e : n = y
      · exact .inr (by simp [Label.names, e])
      · exact .inl (mem_fn_nu.2 ⟨hm, e⟩)
    · exact .inr (by simpa [Label.names] using hm)
  | parL Q t h ih =>
    intro n hn
    simp only [fn, List.mem_append] at hn ⊢
    rcases hn with hn | hn
    · rcases ih n hn with hm | hm
      · exact .inl (.inl hm)
      · exact .inr hm
    · exact .inl (.inr hn)
  | parR P t h ih =>
    intro n hn
    simp only [fn, List.mem_append] at hn ⊢
    rcases hn with hn | hn
    · exact .inl (.inl hn)
    · rcases ih n hn with hm | hm
      · exact .inl (.inr hm)
      · exact .inr hm
  | com t₁ t₂ s ih₁ ih₂ =>
    intro n hn
    refine .inl ?_
    simp only [fn, List.mem_append] at hn ⊢
    have aux : n ∈ _ ∨ n ∈ _ → _ := fun (h : n ∈ _ ∨ n ∈ _) => h.elim
      (fun h => Or.inl (t₁.label_fn.1 n h)) (fun h => Or.inr (t₂.label_fn.1 n h))
    rcases hn with hn | hn
    · rcases ih₁ n hn with hm | hm
      · exact .inl hm
      · exact aux (s.names_sub.1 hm)
    · rcases ih₂ n hn with hm | hm
      · exact .inr hm
      · exact aux (s.names_sub.2 hm)
  | closeL t₁ t₂ h ih₁ ih₂ =>
    intro n hn
    refine .inl ?_
    rw [mem_fn_nu] at hn
    simp only [fn, List.mem_append] at hn ⊢
    rcases hn with ⟨hn | hn, hy⟩
    · rcases ih₁ n hn with hm | hm
      · exact .inl hm
      · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm
        · subst hm; exact .inl (t₁.label_fn.1 _ (by simp [Label.fnames]))
        · exact absurd hm hy
    · rcases ih₂ n hn with hm | hm
      · exact .inr hm
      · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm
        · subst hm; exact .inr (t₂.label_fn.1 _ (by simp [Label.fnames]))
        · exact absurd hm hy
  | closeR t₁ t₂ h ih₁ ih₂ =>
    intro n hn
    refine .inl ?_
    rw [mem_fn_nu] at hn
    simp only [fn, List.mem_append] at hn ⊢
    rcases hn with ⟨hn | hn, hy⟩
    · rcases ih₁ n hn with hm | hm
      · exact .inl hm
      · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm
        · subst hm; exact .inl (t₁.label_fn.1 _ (by simp [Label.fnames]))
        · exact absurd hm hy
    · rcases ih₂ n hn with hm | hm
      · exact .inr hm
      · simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm
        · subst hm; exact .inr (t₂.label_fn.1 _ (by simp [Label.fnames]))
        · exact absurd hm hy

/-! ## Transitions up to `≡α` -/

/-- **A transition**: one of an α-variant of the process. -/
def Trans (P : Proc) (α : Label) (Q : Proc) : Prop := ∃ P₀, Alpha P P₀ ∧ TransR P₀ α Q

theorem TransR.toTrans {P Q : Proc} {α : Label} (t : TransR P α Q) : Trans P α Q :=
  ⟨P, .refl _, t⟩

theorem Trans.of_alpha {P P' Q : Proc} {α : Label} (h : Alpha P P') (t : Trans P' α Q) :
    Trans P α Q :=
  let ⟨P₀, h₀, t₀⟩ := t; ⟨P₀, h.trans h₀, t₀⟩

theorem Trans.swap {P Q : Proc} {α : Label} (t : Trans P α Q) (a b : Name) :
    Trans (P.swap a b) (α.swap a b) (Q.swap a b) :=
  let ⟨P₀, h₀, t₀⟩ := t; ⟨P₀.swap a b, h₀.swap a b, t₀.swap a b⟩

theorem Trans.label_fn {P Q : Proc} {α : Label} (t : Trans P α Q) :
    (∀ n ∈ α.fnames, n ∈ P.fn) ∧ (∀ n ∈ α.bn, n ∉ P.fn) := by
  obtain ⟨P₀, h₀, t₀⟩ := t
  exact ⟨fun n hn => (fn_alpha h₀ n).2 (t₀.label_fn.1 n hn),
    fun n hn hm => t₀.label_fn.2 n hn ((fn_alpha h₀ n).1 hm)⟩

theorem Trans.fn_sub {P Q : Proc} {α : Label} (t : Trans P α Q) :
    ∀ n ∈ Q.fn, n ∈ P.fn ∨ n ∈ α.names := by
  obtain ⟨P₀, h₀, t₀⟩ := t
  intro n hn
  rcases t₀.fn_sub n hn with h | h
  · exact .inl ((fn_alpha h₀ n).2 h)
  · exact .inr h

/-- The subject of a transition is free. -/
theorem Trans.subj_fn {P Q : Proc} {α : Label} {a : Name} (t : Trans P α Q)
    (h : α.subj = some a) : a ∈ P.fn := by
  apply t.label_fn.1
  cases α <;> simp_all [Label.subj, Label.fnames]

/-- Two names not free in the source may be exchanged in the label and the
target. -/
theorem Trans.swap_fresh {P Q : Proc} {α : Label} {c d : Name} (t : Trans P α Q)
    (hc : c ∉ P.fn) (hd : d ∉ P.fn) : Trans P (α.swap c d) (Q.swap c d) :=
  Trans.of_alpha (PiDILL.swap_fresh hc hd).symm (t.swap c d)

/-! ## Constructing transitions -/

theorem Trans.res (y : Name) {P Q : Proc} {α : Label} (t : Trans P α Q) (h : y ∉ α.names) :
    Trans (.nu y P) α (.nu y Q) :=
  let ⟨P₀, h₀, t₀⟩ := t; ⟨.nu y P₀, .nu y h₀, .res y t₀ h⟩

theorem Trans.opn (y : Name) {x : Name} {P Q : Proc} (t : Trans P (.out x y) Q) (h : x ≠ y) :
    Trans (.nu y P) (.bout x y) Q :=
  let ⟨P₀, h₀, t₀⟩ := t; ⟨.nu y P₀, .nu y h₀, .opn y t₀ h⟩

theorem Trans.parL {P P' : Proc} (Q : Proc) {α : Label} (t : Trans P α P')
    (h : ∀ n ∈ α.bn, n ∉ Q.fn) : Trans (.par P Q) α (.par P' Q) :=
  let ⟨P₀, h₀, t₀⟩ := t; ⟨.par P₀ Q, .par h₀ (.refl _), .parL Q t₀ h⟩

theorem Trans.parR (P : Proc) {Q Q' : Proc} {α : Label} (t : Trans Q α Q')
    (h : ∀ n ∈ α.bn, n ∉ P.fn) : Trans (.par P Q) α (.par P Q') :=
  let ⟨Q₀, h₀, t₀⟩ := t; ⟨.par P Q₀, .par (.refl _) h₀, .parR P t₀ h⟩

theorem Trans.com {P P' Q Q' : Proc} {α β : Label} (t₁ : Trans P α P') (t₂ : Trans Q β Q')
    (s : Sync α β) : Trans (.par P Q) .tau (.par P' Q') :=
  let ⟨P₀, h₀, t₀⟩ := t₁; let ⟨Q₀, h₀', t₀'⟩ := t₂; ⟨.par P₀ Q₀, .par h₀ h₀', .com t₀ t₀' s⟩

theorem Trans.closeL {P P' Q Q' : Proc} {x y : Name} (t₁ : Trans P (.bout x y) P')
    (t₂ : Trans Q (.inp x y) Q') (h : y ∉ Q.fn) :
    Trans (.par P Q) .tau (.nu y (.par P' Q')) :=
  let ⟨P₀, h₀, t₀⟩ := t₁; let ⟨Q₀, h₀', t₀'⟩ := t₂
  ⟨.par P₀ Q₀, .par h₀ h₀', .closeL t₀ t₀' (fun hm => h ((fn_alpha h₀' y).2 hm))⟩

theorem Trans.closeR {P P' Q Q' : Proc} {x y : Name} (t₁ : Trans P (.inp x y) P')
    (t₂ : Trans Q (.bout x y) Q') (h : y ∉ P.fn) :
    Trans (.par P Q) .tau (.nu y (.par P' Q')) :=
  let ⟨P₀, h₀, t₀⟩ := t₁; let ⟨Q₀, h₀', t₀'⟩ := t₂
  ⟨.par P₀ Q₀, .par h₀ h₀', .closeR t₀ t₀' (fun hm => h ((fn_alpha h₀ y).2 hm))⟩

/-! ## Inverting transitions -/

theorem Trans.nil_inv {Q : Proc} {α : Label} (t : Trans .nil α Q) : False := by
  obtain ⟨P₀, h₀, t₀⟩ := t
  rw [alpha_nil_inv h₀] at t₀; cases t₀

theorem Trans.out_inv {x y : Name} {P Q : Proc} {α : Label} (t : Trans (.out x y P) α Q) :
    α = .out x y ∧ Alpha P Q := by
  obtain ⟨P₀, h₀, t₀⟩ := t
  obtain ⟨P', e, h⟩ := alpha_out_inv h₀
  subst e; cases t₀; exact ⟨rfl, h⟩

theorem Trans.inl_inv {x : Name} {P Q : Proc} {α : Label} (t : Trans (.inl x P) α Q) :
    α = .sel x true ∧ Alpha P Q := by
  obtain ⟨P₀, h₀, t₀⟩ := t
  obtain ⟨P', e, h⟩ := alpha_inl_inv h₀
  subst e; cases t₀; exact ⟨rfl, h⟩

theorem Trans.inr_inv {x : Name} {P Q : Proc} {α : Label} (t : Trans (.inr x P) α Q) :
    α = .sel x false ∧ Alpha P Q := by
  obtain ⟨P₀, h₀, t₀⟩ := t
  obtain ⟨P', e, h⟩ := alpha_inr_inv h₀
  subst e; cases t₀; exact ⟨rfl, h⟩

theorem Trans.case_inv {x : Name} {P Q R : Proc} {α : Label} (t : Trans (.case x P Q) α R) :
    (α = .bra x true ∧ Alpha P R) ∨ (α = .bra x false ∧ Alpha Q R) := by
  obtain ⟨P₀, h₀, t₀⟩ := t
  obtain ⟨P', Q', e, h, h'⟩ := alpha_case_inv h₀
  subst e; cases t₀
  · exact .inl ⟨rfl, h⟩
  · exact .inr ⟨rfl, h'⟩

/-- `x(z).P` receives on `x`; what it continues as, when the name received
is not free in it, is `P` with `z` and the name exchanged. -/
theorem Trans.inp_inv {x z : Name} {P R : Proc} {α : Label} (t : Trans (.inp x z P) α R) :
    ∃ y, α = .inp x y ∧ (y ∉ (Proc.nu z P).fn → R ≡ₛ P.swap z y) := by
  obtain ⟨X, h₀, t₀⟩ := t
  obtain ⟨z', P'', e, hfn, hk⟩ := alpha_inp_inv h₀
  subst e
  cases t₀ with
  | @inp _ _ y _ P₀ e h =>
    refine ⟨y, rfl, fun hy => ?_⟩
    have hy' : y ∉ (Proc.nu z' P'').fn := fun hm => hy ((hfn y).2 hm)
    have h1 : Alpha (P₀.rename y z') (P₀.swap z' y) := by
      by_cases ez : y = z'
      · subst ez; rw [rename_same, swap_self]; exact .refl _
      · exact rename_alpha_swap (fun hm => hy' (mem_fn_nu.2 ⟨(fn_scong e y).2 hm, ez⟩)) h
    exact .trans (.alpha h1) (.trans (e.symm.swap z' y) (.alpha (hk y hy).symm))

/-- The same for a replicated input, which stays. -/
theorem Trans.rep_inv {x z : Name} {P R : Proc} {α : Label} (t : Trans (.rep x z P) α R) :
    ∃ y, α = .inp x y ∧ (y ∉ (Proc.nu z P).fn → R ≡ₛ .par (P.swap z y) (.rep x z P)) := by
  obtain ⟨X, h₀, t₀⟩ := t
  obtain ⟨z', P'', e, hfn, hk⟩ := alpha_rep_inv h₀
  subst e
  cases t₀ with
  | @rep _ _ y _ P₀ e h =>
    refine ⟨y, rfl, fun hy => ?_⟩
    have hy' : y ∉ (Proc.nu z' P'').fn := fun hm => hy ((hfn y).2 hm)
    have h1 : Alpha (P₀.rename y z') (P₀.swap z' y) := by
      by_cases ez : y = z'
      · subst ez; rw [rename_same, swap_self]; exact .refl _
      · exact rename_alpha_swap (fun hm => hy' (mem_fn_nu.2 ⟨(fn_scong e y).2 hm, ez⟩)) h
    exact .par (.trans (.alpha h1) (.trans (e.symm.swap z' y) (.alpha (hk y hy).symm)))
      (.alpha h₀.symm)

theorem Trans.par_inv {P Q R : Proc} {α : Label} (t : Trans (.par P Q) α R) :
    (∃ P' Q₀, Trans P α P' ∧ (∀ n ∈ α.bn, n ∉ Q.fn) ∧ Alpha Q Q₀ ∧ R = .par P' Q₀) ∨
    (∃ P₀ Q', Trans Q α Q' ∧ (∀ n ∈ α.bn, n ∉ P.fn) ∧ Alpha P P₀ ∧ R = .par P₀ Q') ∨
    (∃ β γ P' Q', α = .tau ∧ Trans P β P' ∧ Trans Q γ Q' ∧ Sync β γ ∧ R = .par P' Q') ∨
    (∃ x y P' Q', α = .tau ∧ Trans P (.bout x y) P' ∧ Trans Q (.inp x y) Q' ∧ y ∉ Q.fn ∧
      R = .nu y (.par P' Q')) ∨
    (∃ x y P' Q', α = .tau ∧ Trans P (.inp x y) P' ∧ Trans Q (.bout x y) Q' ∧ y ∉ P.fn ∧
      R = .nu y (.par P' Q')) := by
  obtain ⟨X, h₀, t₀⟩ := t
  obtain ⟨P₀, Q₀, e, hP, hQ⟩ := alpha_par_inv h₀
  subst e
  cases t₀ with
  | parL _ t h =>
    exact .inl ⟨_, _, ⟨_, hP, t⟩, fun n hn hm => h n hn ((fn_alpha hQ n).1 hm), hQ, rfl⟩
  | parR _ t h =>
    exact .inr (.inl ⟨_, _, ⟨_, hQ, t⟩, fun n hn hm => h n hn ((fn_alpha hP n).1 hm), hP, rfl⟩)
  | com t₁ t₂ s => exact .inr (.inr (.inl ⟨_, _, _, _, rfl, ⟨_, hP, t₁⟩, ⟨_, hQ, t₂⟩, s, rfl⟩))
  | closeL t₁ t₂ h =>
    exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, ⟨_, hP, t₁⟩, ⟨_, hQ, t₂⟩,
      fun hm => h ((fn_alpha hQ _).1 hm), rfl⟩)))
  | closeR t₁ t₂ h =>
    exact .inr (.inr (.inr (.inr ⟨_, _, _, _, rfl, ⟨_, hP, t₁⟩, ⟨_, hQ, t₂⟩,
      fun hm => h ((fn_alpha hP _).1 hm), rfl⟩)))

/-- A transition of `(νy)P`: of `P`, after renaming `y` to a name `v`
outside any given list (a), or a bound output of `y` (b). -/
theorem Trans.nu_inv {y : Name} {P R : Proc} {α : Label} (t : Trans (.nu y P) α R)
    (S : List Name) :
    (∃ v R₁, v ∉ S ∧ v ∉ α.names ∧ v ≠ y ∧ v ∉ P.fn ∧ Trans P (α.swap y v) R₁ ∧
      Alpha R (.nu v (R₁.swap y v))) ∨
    (∃ x w R₁, α = .bout x w ∧ x ≠ y ∧ w ∉ (Proc.nu y P).fn ∧ Trans P (.out x y) R₁ ∧
      R = R₁.swap y w) := by
  obtain ⟨X, h₀, t₀⟩ := t
  obtain ⟨v₀, P₀, e, hk⟩ := alpha_nu_inv h₀
  subst e
  have hfn : ∀ n, n ∈ (Proc.nu y P).fn ↔ n ∈ (Proc.nu v₀ P₀).fn := fn_alpha h₀
  cases t₀ with
  | res _ t h =>
    rename_i R₀
    left
    have hv := fresh_not_mem (S ++ α.names ++ y :: v₀ :: P.fn ++ R₀.fn)
    generalize fresh (S ++ α.names ++ y :: v₀ :: P.fn ++ R₀.fn) = v at hv
    simp only [List.mem_append, List.mem_cons, not_or] at hv
    obtain ⟨⟨⟨hvS, hvα⟩, hvy, hvv₀, hvP⟩, hvR⟩ := hv
    have hvfn : v ∉ (Proc.nu y P).fn := fun hm => hvP (mem_fn_nu.1 hm).1
    have t1 : Trans (P.swap y v) α (R₀.swap v₀ v) := by
      have := (t.swap v₀ v).toTrans
      rw [Label.swap_of_not_mem h hvα] at this
      exact Trans.of_alpha (hk v hvfn) this
    have t2 := t1.swap y v
    rw [swap_swap] at t2
    refine ⟨v, _, hvS, hvα, hvy, hvP, t2, ?_⟩
    rw [swap_swap]
    exact .nu_rn v₀ v R₀ (fun hm => hvR (mem_fn_nu.1 hm).1)
  | opn _ t h =>
    rename_i x
    right
    have hv₀ : v₀ ∉ (Proc.nu y P).fn := fun hm => ((mem_fn_nu.1 ((hfn _).1 hm)).2 rfl)
    have hk' := hk v₀ hv₀
    rw [swap_self] at hk'
    have t1 : Trans (P.swap y v₀) (.out x v₀) R := Trans.of_alpha hk' t.toTrans
    have hxP : x ∈ P₀.fn := t.label_fn.1 x (by simp [Label.fnames])
    have hxy : x ≠ y := by
      intro e; subst e
      exact (mem_fn_nu.1 ((hfn x).2 (mem_fn_nu.2 ⟨hxP, h⟩))).2 rfl
    have t2 := t1.swap y v₀
    rw [swap_swap] at t2
    simp only [Label.swap, tr_right] at t2
    rw [tr_of_ne hxy h] at t2
    exact ⟨x, v₀, _, rfl, hxy, hv₀, t2, by rw [swap_swap]⟩

/-- The common case: a label without the bound name that is not a bound
output. -/
theorem Trans.nu_inv' {y : Name} {P R : Proc} {α : Label} (t : Trans (.nu y P) α R)
    (hy : y ∉ α.names) (hb : ∀ x w, α ≠ .bout x w) : ∃ R₀, Trans P α R₀ ∧ Alpha R (.nu y R₀) := by
  rcases t.nu_inv [] with ⟨v, R₁, -, hvα, hvy, hvP, t1, hR⟩ | ⟨x, w, R₁, e, hxy, hw, t1, hR⟩
  · rw [Label.swap_of_not_mem hy hvα] at t1
    refine ⟨R₁, t1, hR.trans (.symm (.nu_rn y v R₁ ?_))⟩
    intro hm
    rcases t1.fn_sub v (mem_fn_nu.1 hm).1 with h | h
    · exact hvP h
    · exact hvα h
  · exact absurd e (hb x w)

end PiDILL

#axioms_within_file [propext, Quot.sound]
