/-
Lemmas on the definitions of `CongNFDefs.lean`: renamings compose,
renaming and the indices a thread uses, an induction principle for
threads, lists matched one to one up to a permutation (`F2`), and the
permutations `permsK` are the bijections of `0, …, k-1`.  G8c, brief 2-3.
Theory file: it ends with its bound on axioms.
-/
import PiDILL.CongNFDefs

namespace PiDILL.CD

/-- Unfold the arithmetic of renamings, split every case, `omega`. -/
macro "cd_split" : tactic =>
  `(tactic| ((try simp only [skip, unskip, unsh, liftN, oplus] at *) <;> (repeat' split) <;> (try omega)))

/-! ## Arithmetic of renamings -/

theorem cd_lift_eq (ρ : Nat → Nat) : lift ρ = liftN 1 ρ := by
  funext i; cases i <;> simp [lift, liftN]

theorem cd_liftN_zero (ρ : Nat → Nat) : liftN 0 ρ = ρ := by
  funext i; simp [liftN]

theorem cd_liftN_id (k : Nat) : liftN k (fun i => i) = fun i => i := by
  funext i; simp only [liftN]; split <;> omega

theorem cd_liftN_comp (k : Nat) (f g : Nat → Nat) (i : Nat) :
    liftN k g (liftN k f i) = liftN k (fun i => g (f i)) i := by
  unfold liftN
  by_cases h : i < k
  · simp [h]
  · have h2 : ¬ (f (i - k) + k < k) := by omega
    simp [h, h2]

theorem cd_liftN_liftN (k m : Nat) (ρ : Nat → Nat) : liftN k (liftN m ρ) = liftN (m + k) ρ := by
  funext i; unfold liftN
  by_cases h : i < k
  · have : i < m + k := by omega
    simp [h, this]
  · by_cases h2 : i - k < m
    · have : i < m + k := by omega
      simp [h, h2, this]; omega
    · have : ¬ i < m + k := by omega
      simp [h, h2, this]
      have : i - k - m = i - (m + k) := by omega
      rw [this]; omega

/-! ## Names -/

theorem cd_vren_vren (f g : Nat → Nat) (x : V) : (x.ren f).ren g = x.ren (fun i => g (f i)) := by
  cases x <;> rfl

theorem cd_vren_id (x : V) : x.ren (fun i => i) = x := by cases x <;> rfl

theorem cd_vren_congr {f g : Nat → Nat} {x : V} (h : ∀ i, x = .b i → f i = g i) :
    x.ren f = x.ren g := by
  cases x with
  | f n => rfl
  | b i => simp [V.ren, h i rfl]

theorem cd_vren_eq_b {ρ : Nat → Nat} {x : V} {j : Nat} : x.ren ρ = .b j ↔ ∃ i, x = .b i ∧ ρ i = j := by
  cases x with
  | f n => simp [V.ren]
  | b i => simp [V.ren]

theorem cd_mem_map_vren {ρ : Nat → Nat} {xs : List V} {j : Nat} :
    V.b j ∈ xs.map (V.ren ρ) ↔ ∃ i, V.b i ∈ xs ∧ ρ i = j := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨i, rfl, rfl⟩ := cd_vren_eq_b.1 he
    exact ⟨i, hx, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, hi, rfl⟩

/-! ## Threads: induction, renaming, used indices -/

/-- Induction on threads, with the threads of both bodies. -/
theorem Th.cd_ind {P : Th → Prop}
    (h : ∀ g xs k ts k₂ ts₂, (∀ t ∈ ts, P t) → (∀ t ∈ ts₂, P t) → P (.mk g xs k ts k₂ ts₂))
    (t : Th) : P t :=
  Th.rec (motive_1 := P) (motive_2 := fun l => ∀ t ∈ l, P t)
    (fun g xs k ts k₂ ts₂ ih ih₂ => h g xs k ts k₂ ts₂ ih ih₂)
    (fun _ h => nomatch h)
    (fun a l ha hl t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ha
      · exact hl t ht)
    t

theorem cd_renL_eq (ρ : Nat → Nat) (l : List Th) : renL ρ l = l.map (Th.ren ρ) := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [renL, ih]

theorem cd_embL_eq (l : List Th) : embL l = l.map Th.emb := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [embL, ih]

theorem cd_usesL_iff (i : Nat) (l : List Th) : usesL i l = true ↔ ∃ t ∈ l, t.uses i = true := by
  induction l with
  | nil => simp [usesL]
  | cons t l ih => simp [usesL, ih]

theorem cd_ren_mk (ρ : Nat → Nat) (g : Nat) (xs : List V) (k : Nat) (ts : List Th) (k₂ : Nat)
    (ts₂ : List Th) : (Th.mk g xs k ts k₂ ts₂).ren ρ =
      .mk g (xs.map (V.ren ρ)) k (ts.map (Th.ren (liftN k (liftN (bnd g) ρ)))) k₂
        (ts₂.map (Th.ren (liftN k₂ ρ))) := by
  simp [Th.ren, cd_renL_eq]

theorem cd_uses_mk (i g : Nat) (xs : List V) (k : Nat) (ts : List Th) (k₂ : Nat) (ts₂ : List Th) :
    (Th.mk g xs k ts k₂ ts₂).uses i = true ↔
      V.b i ∈ xs ∨ (∃ t ∈ ts, t.uses (i + bnd g + k) = true) ∨
        (∃ t ∈ ts₂, t.uses (i + k₂) = true) := by
  simp [Th.uses, cd_usesL_iff, or_assoc]

theorem cd_ren_ext {f g : Nat → Nat} (h : ∀ i, f i = g i) (t : Th) : t.ren f = t.ren g := by
  have : f = g := funext h
  rw [this]

theorem cd_ren_ren (t : Th) : ∀ (f g : Nat → Nat), (t.ren f).ren g = t.ren (fun i => g (f i)) := by
  induction t using Th.cd_ind with
  | h gg xs k ts k₂ ts₂ ih ih₂ =>
    intro f g
    simp only [cd_ren_mk, List.map_map, Th.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_⟩
    · apply List.map_congr_left; intro x _; exact cd_vren_vren _ _ _
    · apply List.map_congr_left; intro a ha
      simp only [Function.comp]
      rw [ih a ha]
      apply cd_ren_ext; intro i
      rw [cd_liftN_comp]; congr 1; funext j; rw [cd_liftN_comp]
    · apply List.map_congr_left; intro a ha
      simp only [Function.comp]
      rw [ih₂ a ha]
      apply cd_ren_ext; intro i
      rw [cd_liftN_comp]

theorem cd_ren_id (t : Th) : t.ren (fun i => i) = t := by
  induction t using Th.cd_ind with
  | h gg xs k ts k₂ ts₂ ih ih₂ =>
    simp only [cd_ren_mk, cd_liftN_id, Th.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_⟩
    · conv => rhs; rw [← List.map_id xs]
      apply List.map_congr_left; intro x _; exact cd_vren_id x
    · conv => rhs; rw [← List.map_id ts]
      apply List.map_congr_left; intro a ha; exact ih a ha
    · conv => rhs; rw [← List.map_id ts₂]
      apply List.map_congr_left; intro a ha; exact ih₂ a ha

/-- A renaming matters only on the indices used. -/
theorem cd_ren_congr (t : Th) : ∀ {f g : Nat → Nat}, (∀ i, t.uses i = true → f i = g i) →
    t.ren f = t.ren g := by
  induction t using Th.cd_ind with
  | h gg xs k ts k₂ ts₂ ih ih₂ =>
    intro f g h
    simp only [cd_ren_mk, Th.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_⟩
    · apply List.map_congr_left; intro x hx
      exact cd_vren_congr fun i e => h i ((cd_uses_mk ..).2 (.inl (e ▸ hx)))
    · apply List.map_congr_left; intro a ha
      apply ih a ha; intro j hj
      unfold liftN
      by_cases h1 : j < k
      · simp [h1]
      · by_cases h2 : j - k < bnd gg
        · simp [h1, h2]
        · simp only [h1, h2, if_false]
          have := h (j - k - bnd gg) ((cd_uses_mk ..).2 (.inr (.inl ⟨a, ha, by
            have e : j - k - bnd gg + bnd gg + k = j := by omega
            rw [e]; exact hj⟩)))
          rw [this]
    · apply List.map_congr_left; intro a ha
      apply ih₂ a ha; intro j hj
      unfold liftN
      by_cases h1 : j < k₂
      · simp [h1]
      · simp only [h1, if_false]
        have := h (j - k₂) ((cd_uses_mk ..).2 (.inr (.inr ⟨a, ha, by
          have e : j - k₂ + k₂ = j := by omega
          rw [e]; exact hj⟩)))
        rw [this]

theorem cd_renL_congr {l : List Th} {f g : Nat → Nat} (h : ∀ i, usesL i l = true → f i = g i) :
    renL f l = renL g l := by
  simp only [cd_renL_eq]
  apply List.map_congr_left; intro a ha
  exact cd_ren_congr a fun i hi => h i ((cd_usesL_iff ..).2 ⟨a, ha, hi⟩)

theorem cd_renL_renL (l : List Th) (f g : Nat → Nat) :
    renL g (renL f l) = renL (fun i => g (f i)) l := by
  simp only [cd_renL_eq, List.map_map]
  apply List.map_congr_left; intro a _; exact cd_ren_ren a f g

theorem cd_renL_id (l : List Th) : renL (fun i => i) l = l := by
  simp only [cd_renL_eq]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left; intro a _; exact cd_ren_id a

theorem cd_renL_ext {f g : Nat → Nat} (h : ∀ i, f i = g i) (l : List Th) : renL f l = renL g l := by
  have : f = g := funext h
  rw [this]

/-- The indices a renamed thread uses. -/
theorem cd_uses_ren (t : Th) : ∀ (f : Nat → Nat) (j : Nat),
    (t.ren f).uses j = true ↔ ∃ i, t.uses i = true ∧ f i = j := by
  induction t using Th.cd_ind with
  | h gg xs k ts k₂ ts₂ ih ih₂ =>
    intro f j
    rw [cd_ren_mk, cd_uses_mk]
    simp only [List.mem_map]
    constructor
    · rintro (h | ⟨_, ⟨a, ha, rfl⟩, h⟩ | ⟨_, ⟨a, ha, rfl⟩, h⟩)
      · obtain ⟨x, hx, he⟩ := h
        obtain ⟨i, rfl, rfl⟩ := cd_vren_eq_b.1 he
        exact ⟨i, (cd_uses_mk ..).2 (.inl hx), rfl⟩
      · obtain ⟨I, hI, he⟩ := (ih a ha _ _).1 h
        unfold liftN at he
        by_cases h1 : I < k
        · simp [h1] at he; exfalso; omega
        · by_cases h2 : I - k < bnd gg
          · simp [h1, h2] at he; exfalso; omega
          · simp only [h1, h2, if_false] at he
            refine ⟨I - k - bnd gg, (cd_uses_mk ..).2 (.inr (.inl ⟨a, ha, ?_⟩)), by omega⟩
            have e : I - k - bnd gg + bnd gg + k = I := by omega
            rw [e]; exact hI
      · obtain ⟨I, hI, he⟩ := (ih₂ a ha _ _).1 h
        unfold liftN at he
        by_cases h1 : I < k₂
        · simp [h1] at he; exfalso; omega
        · simp only [h1, if_false] at he
          refine ⟨I - k₂, (cd_uses_mk ..).2 (.inr (.inr ⟨a, ha, ?_⟩)), by omega⟩
          have e : I - k₂ + k₂ = I := by omega
          rw [e]; exact hI
    · rintro ⟨i, hi, rfl⟩
      rcases (cd_uses_mk ..).1 hi with h | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
      · exact .inl ⟨_, h, rfl⟩
      · refine .inr (.inl ⟨_, ⟨a, ha, rfl⟩, (ih a ha _ _).2 ⟨_, h, ?_⟩⟩)
        unfold liftN
        have h1 : ¬ (i + bnd gg + k < k) := by omega
        have h2 : ¬ (i + bnd gg + k - k < bnd gg) := by omega
        simp only [h1, h2, if_false]
        have e : i + bnd gg + k - k - bnd gg = i := by omega
        rw [e]
      · refine .inr (.inr ⟨_, ⟨a, ha, rfl⟩, (ih₂ a ha _ _).2 ⟨_, h, ?_⟩⟩)
        unfold liftN
        have h1 : ¬ (i + k₂ < k₂) := by omega
        simp only [h1, if_false]
        have e : i + k₂ - k₂ = i := by omega
        rw [e]

theorem cd_usesL_renL (l : List Th) (f : Nat → Nat) (j : Nat) :
    usesL j (renL f l) = true ↔ ∃ i, usesL i l = true ∧ f i = j := by
  simp only [cd_usesL_iff, cd_renL_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
    obtain ⟨i, hi, he⟩ := (cd_uses_ren a f j).1 h
    exact ⟨i, ⟨a, ha, hi⟩, he⟩
  · rintro ⟨i, ⟨a, ha, hi⟩, he⟩
    exact ⟨_, ⟨a, ha, rfl⟩, (cd_uses_ren a f j).2 ⟨i, hi, he⟩⟩

theorem cd_usesL_append (i : Nat) (l l' : List Th) :
    usesL i (l ++ l') = true ↔ usesL i l = true ∨ usesL i l' = true := by
  simp [cd_usesL_iff, or_and_right, exists_or]

/-! ## Lists matched one to one -/

/-- Two lists related member by member. -/
inductive F2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : F2 R [] []
  | cons {a : α} {b : β} {l : List α} {l' : List β} : R a b → F2 R l l' → F2 R (a :: l) (b :: l')

theorem cd_f2_imp {α β : Type} {R S : α → β → Prop} {a : List α} {b : List β} (h : F2 R a b)
    (hRS : ∀ x ∈ a, ∀ y ∈ b, R x y → S x y) : F2 S a b := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    exact .cons (hRS _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) hr)
      (ih fun x hx y hy => hRS x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

theorem cd_f2_flip {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : F2 R a b) :
    F2 (fun y x => R x y) b a := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons hr ih

theorem cd_f2_map {α β α' β' : Type} {R : α → β → Prop} {S : α' → β' → Prop} {f : α → α'}
    {g : β → β'} {a : List α} {b : List β} (h : F2 R a b)
    (hRS : ∀ x ∈ a, ∀ y ∈ b, R x y → S (f x) (g y)) : F2 S (a.map f) (b.map g) := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    exact .cons (hRS _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) hr)
      (ih fun x hx y hy => hRS x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

theorem cd_f2_append {α β : Type} {R : α → β → Prop} {a a' : List α} {b b' : List β}
    (h : F2 R a b) (h' : F2 R a' b') : F2 R (a ++ a') (b ++ b') := by
  induction h with
  | nil => exact h'
  | cons hr _ ih => exact .cons hr ih

theorem cd_f2_comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {U : α → γ → Prop}
    {a : List α} {b : List β} {c : List γ} (h : F2 R a b) (h' : F2 S b c)
    (hU : ∀ x ∈ a, ∀ y z, R x y → S y z → U x z) : F2 U a c := by
  induction h generalizing c with
  | nil => cases h'; exact .nil
  | cons hr _ ih =>
    cases h' with
    | cons hs h'' =>
      exact .cons (hU _ (List.mem_cons_self ..) _ _ hr hs)
        (ih h'' fun x hx => hU x (List.mem_cons_of_mem _ hx))

/-- A relation member by member carried along a permutation. -/
theorem cd_f2_perm {α β : Type} {R : α → β → Prop} {a a' : List α} (hp : a.Perm a') :
    ∀ {b : List β}, F2 R a b → ∃ b', b.Perm b' ∧ F2 R a' b' := by
  induction hp with
  | nil => intro b h; exact ⟨b, .refl _, h⟩
  | cons x _ ih =>
    intro b h
    cases h with
    | cons hr h =>
      obtain ⟨b', hp', h'⟩ := ih h
      exact ⟨_, hp'.cons _, .cons hr h'⟩
  | swap x y l =>
    intro b h
    cases h with
    | cons hr h =>
      cases h with
      | cons hr' h => exact ⟨_, .swap _ _ _, .cons hr' (.cons hr h)⟩
  | trans _ _ ih₁ ih₂ =>
    intro b h
    obtain ⟨b₁, hp₁, h₁⟩ := ih₁ h
    obtain ⟨b₂, hp₂, h₂⟩ := ih₂ h₁
    exact ⟨b₂, hp₁.trans hp₂, h₂⟩

theorem cd_f2_mem_left {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : F2 R a b) :
    ∀ x ∈ a, ∃ y ∈ b, R x y := by
  induction h with
  | nil => intro x hx; cases hx
  | cons hr _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨y, hy, h⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem cd_f2_mem_right {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : F2 R a b) :
    ∀ y ∈ b, ∃ x ∈ a, R x y := by
  induction h with
  | nil => intro x hx; cases hx
  | cons hr _ ih =>
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨x, hx, h⟩ := ih y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

theorem cd_f2_refl {α : Type} {R : α → α → Prop} {a : List α} (h : ∀ x ∈ a, R x x) : F2 R a a := by
  induction a with
  | nil => exact .nil
  | cons x l ih =>
    exact .cons (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-! ## Picks -/

theorem cd_picks_complete {α : Type} {b : α} : ∀ {l : List α}, b ∈ l →
    ∃ r, (b, r) ∈ picks l ∧ l.Perm (b :: r)
  | [], h => by cases h
  | a :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨l, by simp [picks], .refl _⟩
    · obtain ⟨r, hr, hp⟩ := cd_picks_complete h
      refine ⟨a :: r, ?_, (hp.cons a).trans (.swap _ _ _)⟩
      simp only [picks, List.mem_cons, List.mem_map]
      exact .inr ⟨(b, r), hr, rfl⟩

/-! ## The permutations of a level's binders -/

/-- `σ` is a bijection of `0, …, k-1`. -/
def IsBij (k : Nat) (σ : Nat → Nat) : Prop :=
  ∃ τ : Nat → Nat, ∀ i < k, σ i < k ∧ τ i < k ∧ τ (σ i) = i ∧ σ (τ i) = i

theorem cd_isBij_id (k : Nat) : IsBij k (fun i => i) := ⟨fun i => i, fun i h => ⟨h, h, rfl, rfl⟩⟩

theorem cd_isBij_inv {k : Nat} {σ : Nat → Nat} (h : IsBij k σ) :
    ∃ τ, IsBij k τ ∧ ∀ i < k, σ i < k ∧ τ (σ i) = i := by
  obtain ⟨τ, h⟩ := h
  exact ⟨τ, ⟨σ, fun i hi => ⟨(h i hi).2.1, (h i hi).1, (h i hi).2.2.2, (h i hi).2.2.1⟩⟩,
    fun i hi => ⟨(h i hi).1, (h i hi).2.2.1⟩⟩

theorem cd_isBij_comp {k : Nat} {σ σ' : Nat → Nat} (h : IsBij k σ) (h' : IsBij k σ') :
    IsBij k (fun i => σ' (σ i)) := by
  obtain ⟨τ, h⟩ := h
  obtain ⟨τ', h'⟩ := h'
  refine ⟨fun i => τ (τ' i), fun i hi => ?_⟩
  have a := h i hi
  have b := h' (σ i) a.1
  have c := h' i hi
  have d := h (τ' i) c.2.1
  exact ⟨b.1, d.2.1, by simp [b.2.2.1, a.2.2.1], by simp [d.2.2.2, c.2.2.2]⟩

theorem cd_isBij_lt {k : Nat} {σ : Nat → Nat} (h : IsBij k σ) {i : Nat} (hi : i < k) : σ i < k :=
  let ⟨_, h⟩ := h; (h i hi).1

theorem cd_isBij_inj {k : Nat} {σ : Nat → Nat} (h : IsBij k σ) {i j : Nat} (hi : i < k) (hj : j < k)
    (e : σ i = σ j) : i = j := by
  obtain ⟨τ, h⟩ := h
  rw [← (h i hi).2.2.1, ← (h j hj).2.2.1, e]

theorem cd_permsK_bij : ∀ {k : Nat} {π : Nat → Nat}, π ∈ permsK k → IsBij k π
  | 0, _, _ => ⟨fun i => i, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, π, h => by
    simp only [permsK, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨π', h', m, hm, rfl⟩ := h
    obtain ⟨τ', hτ⟩ := cd_permsK_bij h'
    refine ⟨fun j => if j = m then k else τ' (unskip m j), fun i hi => ?_⟩
    by_cases hik : i < k
    · have a := hτ i hik
      have hs : skip m (π' i) ≠ m := by cd_split
      have e1 : unskip m (skip m (π' i)) = π' i := by cd_split
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [hik, if_true]; cd_split
      · by_cases him : i = m
        · simp [him]
        · simp only [him, if_false]
          have : unskip m i < k := by cd_split
          exact Nat.lt_succ_of_lt (hτ _ this).2.1
      · simp only [hik, if_true, hs, if_false, e1, a.2.2.1]
      · by_cases him : i = m
        · simp [him]
        · simp only [him, if_false]
          have hu : unskip m i < k := by cd_split
          have b := hτ _ hu
          simp only [b.2.1, if_true, b.2.2.2]
          cd_split
    · have hik' : i = k := by omega
      subst hik'
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp; omega
      · by_cases him : i = m
        · simp [him]
        · simp only [him, if_false]
          have hu : unskip m i < i := by cd_split
          exact Nat.lt_succ_of_lt (hτ _ hu).2.1
      · simp
      · by_cases him : i = m
        · simp [him]
        · simp only [him, if_false]
          have hu : unskip m i < i := by cd_split
          have b := hτ _ hu
          simp only [b.2.1, if_true, b.2.2.2]
          cd_split

theorem cd_permsK_complete : ∀ {k : Nat} {σ : Nat → Nat}, IsBij k σ →
    ∃ π ∈ permsK k, ∀ i < k, π i = σ i
  | 0, _, _ => ⟨fun i => i, by simp [permsK], fun i h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, σ, ⟨τ, h⟩ => by
    let m := σ k
    have hm : m < k + 1 := (h k (Nat.lt_succ_self k)).1
    have hne : ∀ i < k, σ i ≠ m := by
      intro i hi e
      have h1 := (h i (Nat.lt_succ_of_lt hi)).2.2.1
      rw [e] at h1
      have h2 : τ m = k := (h k (Nat.lt_succ_self k)).2.2.1
      omega
    have hb : IsBij k (fun i => unskip m (σ i)) := by
      refine ⟨fun j => τ (skip m j), fun i hi => ?_⟩
      have a := h i (Nat.lt_succ_of_lt hi)
      have hn := hne i hi
      have hsk : skip m i < k + 1 := by cd_split
      have hsm : skip m i ≠ m := by cd_split
      have b := h (skip m i) hsk
      have hτk : τ (skip m i) ≠ k := by
        intro e; rw [e] at b; exact hsm b.2.2.2.symm
      refine ⟨?_, ?_, ?_, ?_⟩
      · show unskip m (σ i) < k
        cd_split
      · show τ (skip m i) < k
        omega
      · show τ (skip m (unskip m (σ i))) = i
        have : skip m (unskip m (σ i)) = σ i := by cd_split
        rw [this, a.2.2.1]
      · show unskip m (σ (τ (skip m i))) = i
        rw [b.2.2.2]; cd_split
    obtain ⟨π', hπ', he⟩ := cd_permsK_complete hb
    refine ⟨fun i => if i < k then skip m (π' i) else m, ?_, fun i hi => ?_⟩
    · simp only [permsK, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨π', hπ', m, hm, rfl⟩
    · by_cases hik : i < k
      · simp only [hik, if_true, he i hik]
        have := hne i hik
        cd_split
      · have : i = k := by omega
        subst this; simp [m]

theorem cd_oplus_congr {ρ : Nat → Nat} {k : Nat} {π σ : Nat → Nat} (h : ∀ i < k, π i = σ i) :
    oplus ρ k π = oplus ρ k σ := by
  funext i; unfold oplus; split
  · exact h i ‹_›
  · rfl

end PiDILL.CD

#axioms_within_file [propext, Quot.sound]
