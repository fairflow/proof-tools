/-
The principal lemmas of subject reduction (CPT Lemmas A.2 to A.10, in the
form G3 needs): what a typed process continues as after an action on the
channel it provides, or on a linear or unrestricted name it uses.  Proved
by strong induction on the size of a typing, so that the bound name of a
cut, a Tcut! or a T!L may be renamed before the hypothesis of induction
is used.  Towards G3 (`SubjectReduction`), brief 2-2.  Theory file: it
ends with its bound on axioms.
-/
import PiDILL.TypLemmas

namespace PiDILL

open DILL Proc

/-! ## The size of a typing, and the swap of a typing as data -/

def Typ.size : {j : PJ} → Typ j → Nat
  | _, .oneL _ _ _ _ d => d.size + 1
  | _, .oneR _ => 1
  | _, .tensorL _ _ _ _ _ _ _ d => d.size + 1
  | _, .tensorR _ _ _ _ _ d₁ d₂ => d₁.size + d₂.size + 1
  | _, .lolliL _ _ _ _ _ _ _ _ _ d₁ d₂ => d₁.size + d₂.size + 1
  | _, .lolliR _ d => d.size + 1
  | _, .cut _ _ _ _ _ _ _ d₁ d₂ => d₁.size + d₂.size + 1
  | _, .cutU _ _ _ _ _ d₁ d₂ => d₁.size + d₂.size + 1
  | _, .copy _ _ _ _ _ _ d => d.size + 1
  | _, .bangL _ _ _ _ _ _ _ _ d => d.size + 1
  | _, .bangR _ d => d.size + 1
  | _, .plusL _ _ _ _ _ _ d₁ d₂ => d₁.size + d₂.size + 1
  | _, .withL₂ _ _ _ _ _ _ d => d.size + 1
  | _, .withR _ d₁ d₂ => d₁.size + d₂.size + 1
  | _, .withL₁ _ _ _ _ _ _ d => d.size + 1
  | _, .plusR₁ _ d => d.size + 1
  | _, .plusR₂ _ d => d.size + 1
  | _, .equiv _ d => d.size + 1

theorem Typ.size_pos {j : PJ} (t : Typ j) : 0 < t.size := by
  cases t <;> simp [Typ.size]

/-- `Typ.swap` as a function on typings. -/
def Typ.swapD (a b : Name) : {j : PJ} → Typ j → Typ (j.swap a b)
  | _, .oneL x Δ h w d =>
      .oneL (tr a b x) (Δ.map (hs a b)) (h.map (hs a b)) (PJ.swap_nodup w a b) (d.swapD a b)
  | _, .oneR w => .oneR (PJ.swap_nodup w a b)
  | _, .tensorL x y A B Δ h w d =>
      .tensorL (tr a b x) (tr a b y) A B (Δ.map (hs a b)) (h.map (hs a b))
        (PJ.swap_nodup w a b) (d.swapD a b)
  | _, .tensorR Δ Δ' h w fr d₁ d₂ =>
      .tensorR (Δ.map (hs a b)) (Δ'.map (hs a b))
        (by simpa only [List.map_append] using h.map (hs a b))
        (PJ.swap_nodup w a b) (PJ.swap_not_mem fr a b) (d₁.swapD a b) (d₂.swapD a b)
  | _, .lolliL x y A B Δ Δ' h w fr d₁ d₂ =>
      .lolliL (tr a b x) (tr a b y) A B (Δ.map (hs a b)) (Δ'.map (hs a b))
        (by simpa only [List.map_append, List.map_cons, hs] using h.map (hs a b))
        (PJ.swap_nodup w a b) (PJ.swap_not_mem fr a b) (d₁.swapD a b) (d₂.swapD a b)
  | _, .lolliR w d => .lolliR (PJ.swap_nodup w a b) (d.swapD a b)
  | _, .cut x A Δ Δ' h w fr d₁ d₂ =>
      .cut (tr a b x) A (Δ.map (hs a b)) (Δ'.map (hs a b))
        (by simpa only [List.map_append] using h.map (hs a b))
        (PJ.swap_nodup w a b) (PJ.swap_not_mem fr a b) (d₁.swapD a b) (d₂.swapD a b)
  | _, .cutU u y A w fr d₁ d₂ =>
      .cutU (tr a b u) (tr a b y) A (PJ.swap_nodup w a b) (PJ.swap_not_mem fr a b)
        (d₁.swapD a b) (d₂.swapD a b)
  | _, .copy u y A hΓ w fr d =>
      .copy (tr a b u) (tr a b y) A (List.mem_map_of_mem (f := hs a b) hΓ)
        (PJ.swap_nodup w a b) (PJ.swap_not_mem fr a b) (d.swapD a b)
  | _, @Typ.bangL _ _ P P' _ _ x u A Δ h hb hr w d =>
      .bangL (tr a b x) (tr a b u) A (Δ.map (hs a b)) (h.map (hs a b))
        (by rw [mem_bn_swap, tr_tr]; exact hb)
        (by show Proc.swap a b P' = _; rw [hr, swap_rename])
        (PJ.swap_nodup w a b) (d.swapD a b)
  | _, .bangR w d => .bangR (PJ.swap_nodup w a b) (d.swapD a b)
  | _, .plusL x A B Δ h w d₁ d₂ =>
      .plusL (tr a b x) A B (Δ.map (hs a b)) (h.map (hs a b)) (PJ.swap_nodup w a b)
        (d₁.swapD a b) (d₂.swapD a b)
  | _, .withL₂ x A B Δ h w d =>
      .withL₂ (tr a b x) A B (Δ.map (hs a b)) (h.map (hs a b)) (PJ.swap_nodup w a b) (d.swapD a b)
  | _, .withR w d₁ d₂ => .withR (PJ.swap_nodup w a b) (d₁.swapD a b) (d₂.swapD a b)
  | _, .withL₁ x A B Δ h w d =>
      .withL₁ (tr a b x) A B (Δ.map (hs a b)) (h.map (hs a b)) (PJ.swap_nodup w a b) (d.swapD a b)
  | _, .plusR₁ w d => .plusR₁ (PJ.swap_nodup w a b) (d.swapD a b)
  | _, .plusR₂ w d => .plusR₂ (PJ.swap_nodup w a b) (d.swapD a b)
  | _, .equiv e d => .equiv (e.swap a b) (d.swapD a b)

theorem Typ.size_swapD {j : PJ} (t : Typ j) (a b : Name) : (t.swapD a b).size = t.size := by
  induction t with
  | oneR _ => rfl
  | oneL _ _ _ _ _ ih => simp only [Typ.swapD, Typ.size]; exact congrArg (· + 1) ih
  | tensorL _ _ _ _ _ _ _ _ ih => simp only [Typ.swapD, Typ.size]; exact congrArg (· + 1) ih
  | lolliR _ _ ih => simp only [Typ.swapD, Typ.size]; exact congrArg (· + 1) ih
  | copy _ _ _ _ _ _ _ ih => simp only [Typ.swapD, Typ.size]; exact congrArg (· + 1) ih
  | bangL _ _ _ _ _ _ _ _ _ ih => simp only [Typ.swapD, Typ.size]; exact congrArg (· + 1) ih
  | bangR _ _ ih => simp only [Typ.swapD, Typ.size]; exact congrArg (· + 1) ih
  | withL₂ _ _ _ _ _ _ _ ih => simp only [Typ.swapD, Typ.size]; exact congrArg (· + 1) ih
  | withL₁ _ _ _ _ _ _ _ ih => simp only [Typ.swapD, Typ.size]; exact congrArg (· + 1) ih
  | plusR₁ _ _ ih => simp only [Typ.swapD, Typ.size]; exact congrArg (· + 1) ih
  | plusR₂ _ _ ih => simp only [Typ.swapD, Typ.size]; exact congrArg (· + 1) ih
  | equiv _ _ ih => simp only [Typ.swapD, Typ.size]; exact congrArg (· + 1) ih
  | tensorR _ _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [Typ.swapD, Typ.size]; exact (congrArg (· + 1) (congr (congrArg (· + ·) ih₁) ih₂))
  | lolliL _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [Typ.swapD, Typ.size]; exact (congrArg (· + 1) (congr (congrArg (· + ·) ih₁) ih₂))
  | cut _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [Typ.swapD, Typ.size]; exact (congrArg (· + 1) (congr (congrArg (· + ·) ih₁) ih₂))
  | cutU _ _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [Typ.swapD, Typ.size]; exact (congrArg (· + 1) (congr (congrArg (· + ·) ih₁) ih₂))
  | plusL _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [Typ.swapD, Typ.size]; exact (congrArg (· + 1) (congr (congrArg (· + ·) ih₁) ih₂))
  | withR _ _ _ ih₁ ih₂ =>
    simp only [Typ.swapD, Typ.size]; exact (congrArg (· + 1) (congr (congrArg (· + ·) ih₁) ih₂))

/-- A typing at an equal judgment. -/
def Typ.cast' {j j' : PJ} (h : j = j') (t : Typ j) : Typ j' := h ▸ t

theorem Typ.size_cast' {j j' : PJ} (h : j = j') (t : Typ j) : (Typ.cast' h t).size = t.size := by
  subst h; rfl

theorem PJ.swap_eq {Γ Ξ : List Hyp} {P : Proc} {z a b : Name} {C : Form}
    (h₁ : ∀ p ∈ Γ, p.1 ≠ a ∧ p.1 ≠ b) (h₂ : ∀ p ∈ Ξ, p.1 ≠ a ∧ p.1 ≠ b) :
    PJ.swap a b ⟨Γ, Ξ, P, z, C⟩ = ⟨Γ, Ξ, P.swap a b, tr a b z, C⟩ := by
  simp only [PJ.swap, map_hs_id h₁, map_hs_id h₂]

theorem PJ.swap_eq_cons {Γ Ξ : List Hyp} {P : Proc} {z a b : Name} {C A : Form}
    (h₁ : ∀ p ∈ Γ, p.1 ≠ a ∧ p.1 ≠ b) (h₂ : ∀ p ∈ Ξ, p.1 ≠ a ∧ p.1 ≠ b) (hz : z ≠ a ∧ z ≠ b) :
    PJ.swap a b ⟨Γ, (a, A) :: Ξ, P, z, C⟩ = ⟨Γ, (b, A) :: Ξ, P.swap a b, z, C⟩ := by
  simp only [PJ.swap, List.map_cons, map_hs_id h₁, map_hs_id h₂, hs, tr_left, tr_of_ne hz.1 hz.2]

theorem PJ.swap_eq_unr {Γ Ξ : List Hyp} {P : Proc} {z a b : Name} {C A : Form}
    (h₁ : ∀ p ∈ Γ, p.1 ≠ a ∧ p.1 ≠ b) (h₂ : ∀ p ∈ Ξ, p.1 ≠ a ∧ p.1 ≠ b) (hz : z ≠ a ∧ z ≠ b) :
    PJ.swap a b ⟨(a, A) :: Γ, Ξ, P, z, C⟩ = ⟨(b, A) :: Γ, Ξ, P.swap a b, z, C⟩ := by
  simp only [PJ.swap, List.map_cons, map_hs_id h₁, map_hs_id h₂, hs, tr_left, tr_of_ne hz.1 hz.2]

/-- Names of a judgment all different from two names, from non-membership. -/
theorem ne_names {Γ Ξ : List Hyp} {P : Proc} {z a : Name} {C : Form}
    (ha : a ∉ (PJ.mk Γ Ξ P z C).names) :
    (∀ p ∈ Γ, p.1 ≠ a) ∧ (∀ p ∈ Ξ, p.1 ≠ a) ∧ z ≠ a := by
  refine ⟨fun p hp e => ha ?_, fun p hp e => ha ?_, fun e => ha ?_⟩
  · rw [← e]; exact mem_names_unr (A := p.2) hp
  · rw [← e]; exact mem_names_lin (A := p.2) hp
  · rw [← e]; exact mem_names_chan

/-! ## Renaming the bound name of the last rule -/

/-- The cut name renamed. -/
theorem cut_rename {Γ Ξ Δ₁ Δ₂ : List Hyp} {P₁ P₂ P : Proc} {w z : Name} {W C : Form}
    (d₁ : Typ ⟨Γ, Δ₁, P₁, w, W⟩) (d₂ : Typ ⟨Γ, (w, W) :: Δ₂, P₂, z, C⟩) (h : Ξ.Perm (Δ₁ ++ Δ₂))
    (fr : w ∉ (PJ.mk Γ Ξ P z C).names) {w' : Name} (hw' : w' ∉ (PJ.mk Γ Ξ P z C).names) :
    ∃ (d₁' : Typ ⟨Γ, Δ₁, P₁.swap w w', w', W⟩) (d₂' : Typ ⟨Γ, (w', W) :: Δ₂, P₂.swap w w', z, C⟩),
      d₁'.size = d₁.size ∧ d₂'.size = d₂.size := by
  obtain ⟨g1, g2, g3⟩ := ne_names fr
  obtain ⟨k1, k2, k3⟩ := ne_names hw'
  have hΔ₁ : ∀ p ∈ Δ₁, p.1 ≠ w ∧ p.1 ≠ w' := fun p hp =>
    ⟨g2 p (h.symm.subset (List.mem_append_left _ hp)), k2 p (h.symm.subset (List.mem_append_left _ hp))⟩
  have hΔ₂ : ∀ p ∈ Δ₂, p.1 ≠ w ∧ p.1 ≠ w' := fun p hp =>
    ⟨g2 p (h.symm.subset (List.mem_append_right _ hp)), k2 p (h.symm.subset (List.mem_append_right _ hp))⟩
  have hΓ : ∀ p ∈ Γ, p.1 ≠ w ∧ p.1 ≠ w' := fun p hp => ⟨g1 p hp, k1 p hp⟩
  have e1 : PJ.swap w w' ⟨Γ, Δ₁, P₁, w, W⟩ = ⟨Γ, Δ₁, P₁.swap w w', w', W⟩ := by
    rw [PJ.swap_eq hΓ hΔ₁, tr_left]
  have e2 := PJ.swap_eq_cons (P := P₂) (A := W) (C := C) hΓ hΔ₂ ⟨g3, k3⟩
  exact ⟨Typ.cast' e1 (d₁.swapD w w'), Typ.cast' e2 (d₂.swapD w w'),
    by rw [Typ.size_cast', Typ.size_swapD], by rw [Typ.size_cast', Typ.size_swapD]⟩

/-- The Tcut! name renamed. -/
theorem cutU_rename {Γ Ξ : List Hyp} {P₁ P₂ P : Proc} {u y z : Name} {A C : Form}
    (d₁ : Typ ⟨Γ, [], P₁, y, A⟩) (d₂ : Typ ⟨(u, A) :: Γ, Ξ, P₂, z, C⟩)
    (fr : u ∉ (PJ.mk Γ Ξ P z C).names) {u' : Name} (hu' : u' ∉ (PJ.mk Γ Ξ P z C).names) :
    ∃ (d₁' : Typ ⟨Γ, [], P₁.swap u u', tr u u' y, A⟩)
      (d₂' : Typ ⟨(u', A) :: Γ, Ξ, P₂.swap u u', z, C⟩),
      d₁'.size = d₁.size ∧ d₂'.size = d₂.size := by
  obtain ⟨g1, g2, g3⟩ := ne_names fr
  obtain ⟨k1, k2, k3⟩ := ne_names hu'
  have hΓ : ∀ p ∈ Γ, p.1 ≠ u ∧ p.1 ≠ u' := fun p hp => ⟨g1 p hp, k1 p hp⟩
  have hΞ : ∀ p ∈ Ξ, p.1 ≠ u ∧ p.1 ≠ u' := fun p hp => ⟨g2 p hp, k2 p hp⟩
  have e1 : PJ.swap u u' ⟨Γ, [], P₁, y, A⟩ = ⟨Γ, [], P₁.swap u u', tr u u' y, A⟩ :=
    PJ.swap_eq hΓ (by simp)
  have e2 := PJ.swap_eq_unr (P := P₂) (A := A) (C := C) hΓ hΞ ⟨g3, k3⟩
  exact ⟨Typ.cast' e1 (d₁.swapD u u'), Typ.cast' e2 (d₂.swapD u u'),
    by rw [Typ.size_cast', Typ.size_swapD], by rw [Typ.size_cast', Typ.size_swapD]⟩

/-- The process of a Tcut! with its name renamed. -/
theorem alpha_cutU_rename {u y u' : Name} {P₁ P₂ : Proc}
    (h : u' ∉ (Proc.nu u (.rep u y P₁ ∣ P₂)).fn) :
    Alpha (.nu u (.rep u y P₁ ∣ P₂)) (.nu u' (.rep u' (tr u u' y) (P₁.swap u u') ∣ P₂.swap u u')) := by
  have := Alpha.nu_rn u u' (.rep u y P₁ ∣ P₂) h
  simpa only [Proc.swap, tr_left] using this

/-- A name of the linear zone, other than the head, not free in the
premise of a left rule: the head is not among the premise's names. -/
theorem head_not_mem {Γ Ξ Δ : List Hyp} {P P' : Proc} {x z : Name} {A C : Form}
    (h : Ξ.Perm ((x, A) :: Δ)) (w : (PJ.mk Γ Ξ P z C).names.Nodup) :
    x ∉ (PJ.mk Γ Δ P' z C).names := by
  nm (x) [w] [h] [] [z]

/-- The side condition of T!L that `rename_pull` asks. -/
theorem bangL_hf {Γ Ξ Δ : List Hyp} {P P' : Proc} {x u z : Name} {A C : Form}
    (h : Ξ.Perm ((x, !A) :: Δ)) (w : (PJ.mk Γ Ξ P' z C).names.Nodup)
    (d : Typ ⟨(u, A) :: Γ, Δ, P, z, C⟩) : x ∉ P.fn ∨ x = u := by
  by_cases hxu : x = u
  · exact .inr hxu
  · refine .inl fun hm => ?_
    have hm' := d.fn_names hm
    have hx := head_not_mem (P' := P) (Γ := Γ) h w
    simp only [PJ.names, List.map_cons, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at hm' hx
    rcases hm' with ((e | h1) | h1) | e
    · exact hxu e
    · exact hx (.inl (.inl h1))
    · exact hx (.inl (.inr h1))
    · exact hx (.inr e)

theorem bangL_rename {Γ Ξ Δ : List Hyp} {P : Proc} {x u z : Name} {A C : Form}
    (h : Ξ.Perm ((x, !A) :: Δ)) (w : (PJ.mk Γ Ξ (P.rename x u) z C).names.Nodup)
    (hb : x ∉ P.bn) (d : Typ ⟨(u, A) :: Γ, Δ, P, z, C⟩) (hxu : x ≠ u) {u' : Name}
    (hu' : u' ∉ (PJ.mk Γ Ξ (P.rename x u) z C).names) (hu'P : u' ∉ P.fn) (huu' : u' ≠ u) :
    ∃ d' : Typ ⟨(u', A) :: Γ, Δ, P.swap u u', z, C⟩, d'.size = d.size ∧
      Alpha (P.rename x u) ((P.swap u u').rename x u') ∧ x ∉ (P.swap u u').bn ∧
      x ∉ (P.swap u u').fn := by
  have hw := d.nodup
  have hxP : x ∉ P.fn := (bangL_hf h w d).resolve_right hxu
  have hxΞ : (x, !A) ∈ Ξ := h.symm.subset (List.mem_cons_self ..)
  have hux' : u' ≠ x := fun e => hu' (by rw [e]; exact mem_names_lin (A := !A) hxΞ)
  obtain ⟨k1, k2, k3⟩ := ne_names hu'
  obtain ⟨hu1, hu2, hu3⟩ := ne_names (unr_head_not_mem (P' := P) hw)
  have hΓ : ∀ p ∈ Γ, p.1 ≠ u ∧ p.1 ≠ u' := fun p hp => ⟨hu1 p hp, k1 p hp⟩
  have hΔ : ∀ p ∈ Δ, p.1 ≠ u ∧ p.1 ≠ u' := fun p hp =>
    ⟨hu2 p hp, k2 p (h.symm.subset (List.mem_cons_of_mem _ hp))⟩
  have e := PJ.swap_eq_unr (P := P) (A := A) (C := C) hΓ hΔ ⟨hu3, k3⟩
  have hxb : x ∉ (P.swap u u').bn := by
    rw [mem_bn_swap, tr_of_ne hxu (Ne.symm hux')]; exact hb
  have hxf : x ∉ (P.swap u u').fn := by
    rw [mem_fn_swap, tr_of_ne hxu (Ne.symm hux')]; exact hxP
  refine ⟨Typ.cast' e (d.swapD u u'), by rw [Typ.size_cast', Typ.size_swapD], ?_, hxb, hxf⟩
  have key : (P.swap u u').swap u' x = (P.swap u x).swap u u' := by
    simp only [swap_eq_mapN, mapN_mapN]; apply mapN_congr; intro n
    simp only [tr]; repeat' split
    all_goals simp_all
  refine .trans (rename_alpha_swap hxP hb) (.trans ?_ (.symm (rename_alpha_swap hxf hxb)))
  rw [key]
  apply Alpha.symm
  apply swap_fresh
  · rw [mem_fn_swap, tr_left]; exact hxP
  · rw [mem_fn_swap, tr_of_ne huu' hux']; exact hu'P

/-! ## Helpers for the cases -/

theorem Typ.swap_hd {Γ L : List Hyp} {P : Proc} {z y' y : Name} {A C : Form}
    (t : Typ ⟨Γ, (y', A) :: L, P, z, C⟩) (hy : y ∉ (PJ.mk Γ L P z C).names) :
    Nonempty (Typ ⟨Γ, (y, A) :: L, P.swap y' y, z, C⟩) := by
  by_cases e : y = y'
  · subst e; rw [swap_self]; exact ⟨t⟩
  · have hw := t.nodup
    have hy' : y' ∉ (PJ.mk Γ L P z C).names := by nm (y') [hw] [] [] [z]
    obtain ⟨g1, g2, g3⟩ := ne_names hy'
    obtain ⟨k1, k2, k3⟩ := ne_names hy
    obtain ⟨d⟩ := t.swap y' y
    rw [PJ.swap_eq_cons (fun p hp => ⟨g1 p hp, k1 p hp⟩) (fun p hp => ⟨g2 p hp, k2 p hp⟩)
      ⟨g3, k3⟩] at d
    exact ⟨d⟩

theorem Typ.swap_chan {Γ Δ : List Hyp} {P : Proc} {y' y : Name} {A : Form}
    (t : Typ ⟨Γ, Δ, P, y', A⟩) (hyΓ : ∀ p ∈ Γ, p.1 ≠ y) (hyΔ : ∀ p ∈ Δ, p.1 ≠ y) :
    Nonempty (Typ ⟨Γ, Δ, P.swap y' y, y, A⟩) := by
  have hw := t.nodup
  have g1 : ∀ p ∈ Γ, p.1 ≠ y' := fun p hp e => unr_ne_chan hw (A := p.2) (e ▸ hp) rfl
  have g2 : ∀ p ∈ Δ, p.1 ≠ y' := fun p hp e => lin_ne_chan hw (A := p.2) (e ▸ hp) rfl
  obtain ⟨d⟩ := t.swap y' y
  rw [PJ.swap_eq (fun p hp => ⟨g1 p hp, hyΓ p hp⟩) (fun p hp => ⟨g2 p hp, hyΔ p hp⟩), tr_left] at d
  exact ⟨d⟩

/-- A linear name of a judgment's names, not unrestricted and not the
channel: in the linear zone. -/
theorem lin_of_names {Γ Δ : List Hyp} {P : Proc} {x z : Name} {C : Form}
    (h : x ∈ (PJ.mk Γ Δ P z C).names) (h1 : ∀ A, (x, A) ∉ Γ) (h2 : x ≠ z) :
    ∃ A, (x, A) ∈ Δ := by
  simp only [PJ.names, List.mem_append, List.mem_map, List.mem_singleton] at h
  rcases h with (⟨p, hp, e⟩ | ⟨p, hp, e⟩) | e
  · exact absurd (e ▸ hp) (h1 p.2)
  · exact ⟨p.2, e ▸ hp⟩
  · exact absurd e h2

/-- The fresh name for renaming the bound name of a rule. -/
theorem fresh_spec (l : List Name) : ∃ v, ∀ n ∈ l, v ≠ n :=
  ⟨fresh l, fun n hn e => fresh_not_mem l (e ▸ hn)⟩

/-! ### The names of the judgments built in the cases -/

theorem nodup_cons2 {Γ Ξ Δ₀ : List Hyp} {P P' : Proc} {x y z : Name} {A B C C' D : Form}
    (hp : Ξ.Perm ((x, D) :: Δ₀)) (w : (PJ.mk Γ Ξ P z C).names.Nodup)
    (hy : y ∉ (PJ.mk Γ Ξ P z C).names) :
    (PJ.mk Γ ((y, A) :: (x, B) :: Δ₀) P' z C').names.Nodup := by
  nd [w] [hp] [hy] [y, x, z]

theorem nodup_repl1 {Γ Ξ Δ₀ : List Hyp} {P P' : Proc} {x z : Name} {B C C' D : Form}
    (hp : Ξ.Perm ((x, D) :: Δ₀)) (w : (PJ.mk Γ Ξ P z C).names.Nodup) :
    (PJ.mk Γ ((x, B) :: Δ₀) P' z C').names.Nodup := by
  nd [w] [hp] [] [x, z]

theorem nodup_add1 {Γ Δ : List Hyp} {P P' : Proc} {y z : Name} {A C C' : Form}
    (w : (PJ.mk Γ Δ P z C).names.Nodup) (hy : y ∉ (PJ.mk Γ Δ P z C).names) :
    (PJ.mk Γ ((y, A) :: Δ) P' z C').names.Nodup := by
  nd [w] [] [hy] [y, z]

theorem not_mem_cons2 {Γ Ξ Δ₀ : List Hyp} {P P' : Proc} {x y z v : Name} {A B C C' D : Form}
    (hp : Ξ.Perm ((x, D) :: Δ₀)) (hv : v ∉ (PJ.mk Γ Ξ P z C).names) (hvy : v ≠ y) :
    v ∉ (PJ.mk Γ ((y, A) :: (x, B) :: Δ₀) P' z C').names := by
  obtain ⟨hvΓ, hvΞ, hvz⟩ := ne_names hv
  refine not_mem_names_of hvΓ (fun p hm => ?_) hvz
  simp only [List.mem_cons] at hm
  rcases hm with e | e | hm
  · subst e; exact Ne.symm hvy
  · subst e; exact hvΞ (x, D) (hp.symm.subset (List.mem_cons_self ..))
  · exact hvΞ p (hp.symm.subset (List.mem_cons_of_mem _ hm))

theorem not_mem_repl1 {Γ Ξ Δ₀ : List Hyp} {P P' : Proc} {x z v : Name} {B C C' D : Form}
    (hp : Ξ.Perm ((x, D) :: Δ₀)) (hv : v ∉ (PJ.mk Γ Ξ P z C).names) :
    v ∉ (PJ.mk Γ ((x, B) :: Δ₀) P' z C').names := by
  obtain ⟨hvΓ, hvΞ, hvz⟩ := ne_names hv
  refine not_mem_names_of hvΓ (fun p hm => ?_) hvz
  rcases List.mem_cons.1 hm with e | hm
  · subst e; exact hvΞ (x, D) (hp.symm.subset (List.mem_cons_self ..))
  · exact hvΞ p (hp.symm.subset (List.mem_cons_of_mem _ hm))

theorem not_mem_add1 {Γ Δ : List Hyp} {P P' : Proc} {y z v : Name} {A C C' : Form}
    (hv : v ∉ (PJ.mk Γ Δ P z C).names) (hvy : v ≠ y) :
    v ∉ (PJ.mk Γ ((y, A) :: Δ) P' z C').names := by
  obtain ⟨hvΓ, hvΔ, hvz⟩ := ne_names hv
  refine not_mem_names_of hvΓ (fun p hm => ?_) hvz
  rcases List.mem_cons.1 hm with e | hm
  · subst e; exact Ne.symm hvy
  · exact hvΔ p hm

/-- A name not in a judgment, not in a judgment whose linear zone is in it. -/
theorem not_mem_sub {Γ Ξ Δ : List Hyp} {P P' : Proc} {z z' v : Name} {C C' : Form}
    (hv : v ∉ (PJ.mk Γ Ξ P z C).names) (hΔ : ∀ p ∈ Δ, p ∈ Ξ) (hz : z' ≠ v) :
    v ∉ (PJ.mk Γ Δ P' z' C').names := by
  obtain ⟨hvΓ, hvΞ, -⟩ := ne_names hv
  exact not_mem_names_of hvΓ (fun p hm => hvΞ p (hΔ p hm)) hz

/-- The same, with one more hypothesis at the head of the linear zone. -/
theorem not_mem_sub1 {Γ Ξ Δ : List Hyp} {P P' : Proc} {z z' v w : Name} {C C' W : Form}
    (hv : v ∉ (PJ.mk Γ Ξ P z C).names) (hΔ : ∀ p ∈ Δ, p ∈ Ξ) (hz : z' ≠ v) (hw : w ≠ v) :
    v ∉ (PJ.mk Γ ((w, W) :: Δ) P' z' C').names := by
  obtain ⟨hvΓ, hvΞ, -⟩ := ne_names hv
  refine not_mem_names_of hvΓ (fun p hm => ?_) hz
  rcases List.mem_cons.1 hm with e | hm
  · subst e; exact hw
  · exact hvΞ p (hΔ p hm)

/-- The same, with one more unrestricted hypothesis. -/
theorem not_mem_unr1 {Γ Ξ : List Hyp} {P P' : Proc} {z v w : Name} {C C' W : Form}
    (hv : v ∉ (PJ.mk Γ Ξ P z C).names) (hw : w ≠ v) :
    v ∉ (PJ.mk ((w, W) :: Γ) Ξ P' z C').names := by
  obtain ⟨hvΓ, hvΞ, hvz⟩ := ne_names hv
  refine not_mem_names_of (fun p hm => ?_) hvΞ hvz
  rcases List.mem_cons.1 hm with e | hm
  · subst e; exact hw
  · exact hvΓ p hm

/-! ### Renaming the bound name of a cut, a Tcut!, a T!L: the fresh name -/

theorem fresh_cut (l : List Name) {Γ Ξ : List Hyp} {P₁ P₂ : Proc} {x₀ z : Name} {C : Form} :
    ∃ v, (∀ n ∈ l, v ≠ n) ∧ v ∉ (PJ.mk Γ Ξ (.nu x₀ (P₁ ∣ P₂)) z C).names ∧
      v ∉ (Proc.nu x₀ (P₁ ∣ P₂)).fn := by
  obtain ⟨v, hv⟩ := fresh_spec (l ++ P₁.fn ++ P₂.fn ++ (PJ.mk Γ Ξ (.nu x₀ (P₁ ∣ P₂)) z C).names)
  refine ⟨v, fun n hn => hv n (by simp [hn]), fun h => hv _ (by simp [h]) rfl, fun hm => ?_⟩
  have := (mem_fn_nu.1 hm).1
  simp only [fn, List.mem_append] at this
  rcases this with h | h
  · exact hv v (by simp [h]) rfl
  · exact hv v (by simp [h]) rfl

theorem fresh_cutU (l : List Name) {Γ Ξ : List Hyp} {P₁ P₂ : Proc} {u₀ y₀ z : Name} {C : Form} :
    ∃ v, (∀ n ∈ l, v ≠ n) ∧ v ∉ (PJ.mk Γ Ξ (.nu u₀ (.rep u₀ y₀ P₁ ∣ P₂)) z C).names ∧
      v ∉ (Proc.nu u₀ (.rep u₀ y₀ P₁ ∣ P₂)).fn := by
  obtain ⟨v, hv⟩ := fresh_spec (l ++ u₀ :: P₁.fn ++ P₂.fn ++
    (PJ.mk Γ Ξ (.nu u₀ (.rep u₀ y₀ P₁ ∣ P₂)) z C).names)
  refine ⟨v, fun n hn => hv n (by simp [hn]), fun h => hv _ (by simp [h]) rfl, fun hm => ?_⟩
  have := (mem_fn_nu.1 hm).1
  simp only [fn, List.mem_append, List.mem_cons, List.mem_filter] at this
  rcases this with (h | ⟨h, -⟩) | h
  · exact hv v (by simp [h]) rfl
  · exact hv v (by simp [h]) rfl
  · exact hv v (by simp [h]) rfl

theorem fresh_bangL (l : List Name) {Γ Ξ : List Hyp} {P P' : Proc} {u z : Name} {C : Form} :
    ∃ v, (∀ n ∈ l, v ≠ n) ∧ v ∉ (PJ.mk Γ Ξ P' z C).names ∧ v ∉ P.fn ∧ v ≠ u := by
  obtain ⟨v, hv⟩ := fresh_spec (l ++ u :: P.fn ++ (PJ.mk Γ Ξ P' z C).names)
  exact ⟨v, fun n hn => hv n (by simp [hn]), fun h => hv _ (by simp [h]) rfl,
    fun h => hv _ (by simp [h]) rfl, hv u (by simp)⟩

theorem not_mem_names_inp {x y : Name} :
    ∀ {v : Name}, v ≠ x → v ≠ y → v ∉ (Label.inp x y).names := by
  intro v h1 h2 h; simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at h
  exact h.elim h1 h2

theorem not_mem_names_bout {x y : Name} :
    ∀ {v : Name}, v ≠ x → v ≠ y → v ∉ (Label.bout x y).names := by
  intro v h1 h2 h; simp only [Label.names, List.mem_cons, List.not_mem_nil, or_false] at h
  exact h.elim h1 h2

/-! ## A client receives on `x : A ⊗ B` (CPT Lemma A.1.4 and the client half of A.2) -/

theorem cli_inp_aux : ∀ (n : Nat) {j : PJ} (t : Typ j), t.size ≤ n →
    ∀ {x : Name} {D : Form} {Δ₀ : List Hyp} {y : Name} {R : Proc},
    j.lin.Perm ((x, D) :: Δ₀) → Trans j.proc (.inp x y) R → y ∉ j.names →
    ∃ A B, D = A ⊗ B ∧ Nonempty (Typ ⟨j.unr, (y, A) :: (x, B) :: Δ₀, R, j.chan, j.goal⟩) := by
  intro n
  induction n with
  | zero => intro j t hs; exact absurd t.size_pos (by omega)
  | succ n ih =>
    intro j t hs x D Δ₀ y R hp t' hy
    have hxD : (x, D) ∈ j.lin := hp.symm.subset (List.mem_cons_self ..)
    cases t with
    | @oneL Γ Ξ P z C x' Δ h w d =>
      simp only [Typ.size] at hs
      by_cases hxx : x' = x
      · subst hxx
        exact absurd (d.fn_names (t'.subj_fn rfl)) (head_not_mem h w)
      · obtain ⟨Δ₂, hΔ, hΔ₀⟩ := perm_cons_cons_ne (h.symm.trans hp) (fun e => hxx (congrArg Prod.fst e))
        have hy' : y ∉ (PJ.mk Γ Δ P z C).names :=
          not_mem_sub hy (fun p hm => h.symm.subset (List.mem_cons_of_mem _ hm)) (ne_names hy).2.2
        obtain ⟨A, B, eD, ⟨d'⟩⟩ := ih d (by omega) hΔ t' hy'
        exact ⟨A, B, eD, ⟨.oneL x' ((y, A) :: (x, B) :: Δ₂) (by pc [hΔ₀]) (nodup_cons2 hp w hy) d'⟩⟩
    | oneR w => exact absurd (perm_nil_eq' hp.symm) (List.cons_ne_nil _ _)
    | @tensorL Γ Ξ P z C x' y' A' B' Δ h w d =>
      obtain ⟨v, e, hR⟩ := t'.inp_inv
      cases e
      have hxΞ : (x, A' ⊗ B') ∈ Ξ := h.symm.subset (List.mem_cons_self ..)
      obtain rfl := lin_unique w hxD hxΞ
      have hΔ : Δ.Perm Δ₀ := (List.perm_cons _).1 (h.symm.trans hp)
      have t₀ : Typ ⟨Γ, Ξ, .inp x y' P, z, C⟩ := .tensorL x y' A' B' Δ h w d
      have hyfn : y ∉ (Proc.nu y' P).fn := fun hm => hy (t₀.fn_names (mem_fn_inp.2 (.inr hm)))
      have hy' : y ∉ (PJ.mk Γ ((x, B') :: Δ) P z C).names :=
        not_mem_repl1 (D := A' ⊗ B') h hy
      obtain ⟨d'⟩ := d.swap_hd hy'
      obtain ⟨d''⟩ := d'.perm_lin' ((hΔ.cons _).cons _)
      exact ⟨A', B', rfl, ⟨.equiv (hR hyfn).symm d''⟩⟩
    | @tensorR Γ Ξ P Q x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @lolliL Γ Ξ P Q z C x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @lolliR Γ Ξ P x' y' A' B' w d =>
      obtain ⟨v, e, -⟩ := t'.inp_inv
      cases e
      exact absurd rfl (lin_ne_chan w hxD)
    | @cut Γ Ξ P₁ P₂ z C x₀ A₀ Δ₁ Δ₂ h w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      obtain ⟨v, hv, hvn, hvfn⟩ := fresh_cut [y] (Γ := Γ) (Ξ := Ξ) (P₁ := P₁) (P₂ := P₂) (x₀ := x₀)
        (z := z) (C := C)
      have hvy : v ≠ y := hv y (by simp)
      have hvx : v ≠ x := fun e => hvn (e ▸ mem_names_lin hxD)
      obtain ⟨d₁', d₂', s₁, s₂⟩ := cut_rename d₁ d₂ h fr hvn
      have t₁ : Trans (.nu v (P₁.swap x₀ v ∣ P₂.swap x₀ v)) (.inp x y) R :=
        Trans.of_alpha (.symm (.nu_rn x₀ v _ hvfn)) t'
      have hxΓ : ∀ A, (x, A) ∉ Γ := fun A hm => unr_not_lin w hm hxD
      have hyz := (ne_names hy).2.2
      rcases t₁.nu_inv2 (not_mem_names_inp hvx hvy) with ⟨R₀, t₂, hR⟩ | ⟨_, _, _, e, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, hQ, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨D', hD'⟩ := lin_of_names (d₁'.fn_names (t₃.subj_fn rfl)) hxΓ hvx.symm
          obtain rfl := lin_unique w hxD (h.symm.subset (List.mem_append_left _ hD'))
          obtain ⟨Δ₁e, hΔ₁⟩ : ∃ L, Δ₁.Perm ((x, D) :: L) := ⟨_, perm_cons_erase' hD'⟩
          have hy₁ : y ∉ (PJ.mk Γ Δ₁ (P₁.swap x₀ v) v A₀).names :=
            not_mem_sub hy (fun p hm => h.symm.subset (List.mem_append_left _ hm)) hvy
          obtain ⟨A, B, rfl, ⟨d₁''⟩⟩ := ih d₁' (by omega) hΔ₁ t₃ hy₁
          refine ⟨A, B, rfl, ⟨.equiv ?_ (.cut v A₀ ((y, A) :: (x, B) :: Δ₁e) Δ₂
            (by pc [h, hΔ₁, hp]) (nodup_cons2 hp w hy) (not_mem_cons2 hp hvn hvy) d₁'' d₂')⟩⟩
          exact .symm (.trans (.alpha hR) (.nu v (.par (.refl _) (.alpha hQ.symm))))
        · have hz : x ≠ z := lin_ne_chan w hxD
          obtain ⟨D', hD'⟩ := lin_of_names (d₂'.fn_names (t₃.subj_fn rfl)) hxΓ hz
          rcases List.mem_cons.1 hD' with e | hD'
          · cases e; exact absurd rfl hvx
          obtain rfl := lin_unique w hxD (h.symm.subset (List.mem_append_right _ hD'))
          obtain ⟨Δ₂e, hΔ₂⟩ : ∃ L, Δ₂.Perm ((x, D) :: L) := ⟨_, perm_cons_erase' hD'⟩
          have hy₂ : y ∉ (PJ.mk Γ ((v, A₀) :: Δ₂) (P₂.swap x₀ v) z C).names :=
            not_mem_sub1 hy (fun p hm => h.symm.subset (List.mem_append_right _ hm)) hyz hvy
          obtain ⟨A, B, rfl, ⟨d₂''⟩⟩ := ih d₂' (by omega)
            (show ((v, A₀) :: Δ₂).Perm ((x, D) :: (v, A₀) :: Δ₂e) by pc [hΔ₂]) t₃ hy₂
          obtain ⟨d₂'''⟩ := d₂''.perm_lin' (Ξ' := (v, A₀) :: (y, A) :: (x, B) :: Δ₂e) (by pc [])
          refine ⟨A, B, rfl, ⟨.equiv ?_ (.cut v A₀ Δ₁ ((y, A) :: (x, B) :: Δ₂e)
            (by pc [h, hΔ₂, hp]) (nodup_cons2 hp w hy) (not_mem_cons2 hp hvn hvy) d₁' d₂''')⟩⟩
          exact .symm (.trans (.alpha hR) (.nu v (.par (.alpha hP.symm) (.refl _))))
        all_goals cases e
      · cases e
    | @cutU Γ Ξ P₁ P₂ z C u₀ y₀ A₀ w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      obtain ⟨v, hv, hvn, hvfn⟩ := fresh_cutU [y] (Γ := Γ) (Ξ := Ξ) (P₁ := P₁) (P₂ := P₂)
        (u₀ := u₀) (y₀ := y₀) (z := z) (C := C)
      have hvy : v ≠ y := hv y (by simp)
      have hvx : v ≠ x := fun e => hvn (e ▸ mem_names_lin hxD)
      obtain ⟨d₁', d₂', s₁, s₂⟩ := cutU_rename d₁ d₂ fr hvn
      have t₁ := Trans.of_alpha (alpha_cutU_rename hvfn).symm t'
      rcases t₁.nu_inv2 (not_mem_names_inp hvx hvy) with ⟨R₀, t₂, hR⟩ | ⟨_, _, _, e, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, -, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨_, e, -⟩ := t₃.rep_inv; cases e; exact absurd rfl hvx
        · obtain ⟨A, B, rfl, ⟨d₂''⟩⟩ := ih d₂' (by omega) hp t₃ (not_mem_unr1 hy hvy)
          refine ⟨A, B, rfl, ⟨.equiv ?_ (.cutU v (tr u₀ v y₀) A₀ (nodup_cons2 hp w hy)
            (not_mem_cons2 hp hvn hvy) d₁' d₂'')⟩⟩
          exact .symm (.trans (.alpha hR) (.nu v (.par (.alpha hP.symm) (.refl _))))
        all_goals cases e
      · cases e
    | @copy Γ Ξ P z C u y' A' hΓ w fr d =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @bangL Γ Ξ P P' z C x' u A' Δ h hb hr w d =>
      simp only [Typ.size] at hs
      subst hr
      by_cases hxx : x' = x
      · subst hxx
        have t₁ := t'.rename_pull (bangL_hf h w d) hb
        obtain ⟨b, e⟩ := (d.label t₁).2 u A' (by simp [Label.swap, Label.subj, tr_right])
          (List.mem_cons_self ..)
        simp [Label.swap] at e
      · obtain ⟨Δ₂, hΔ, hΔ₀⟩ := perm_cons_cons_ne (h.symm.trans hp) (fun e => hxx (congrArg Prod.fst e))
        have hx'Ξ : (x', !A') ∈ Ξ := h.symm.subset (List.mem_cons_self ..)
        have hyx' : y ≠ x' := fun e => hy (by rw [e]; exact mem_names_lin hx'Ξ)
        have hΔΞ : ∀ p ∈ Δ, p ∈ Ξ := fun p hm => h.symm.subset (List.mem_cons_of_mem _ hm)
        have hyz := (ne_names hy).2.2
        by_cases hxu : x' = u
        · subst hxu
          rw [rename_same] at t'
          have hy' : y ∉ (PJ.mk ((x', A') :: Γ) Δ P z C).names :=
            not_mem_unr1 (not_mem_sub (P' := .nil) (C' := C) hy hΔΞ hyz) (Ne.symm hyx')
          obtain ⟨A, B, rfl, ⟨d'⟩⟩ := ih d (by omega) hΔ t' hy'
          obtain ⟨d''⟩ := d'.bangL_swap (Ξ := (y, A) :: (x, B) :: Δ₀) (P' := P) (x := x') (by pc [hΔ₀])
            (nodup_cons2 hp w hy)
          rw [swap_self] at d''
          exact ⟨A, B, rfl, ⟨d''⟩⟩
        · obtain ⟨u', hu', hu'n, hu'P, hu'u⟩ := fresh_bangL [y] (Γ := Γ) (Ξ := Ξ) (P := P)
            (P' := P.rename x' u) (u := u) (z := z) (C := C)
          have hu'y : u' ≠ y := hu' y (by simp)
          obtain ⟨d', s', hα, hb', hf'⟩ := bangL_rename h w hb d hxu hu'n hu'P hu'u
          have t₁ := (Trans.of_alpha hα.symm t').rename_pull (.inl hf') hb'
          have hxu' : x ≠ u' := fun e => hu'n (e ▸ mem_names_lin hxD)
          rw [show (Label.inp x y).swap u' x' = .inp x y by
            simp [Label.swap, tr_of_ne hxu' (Ne.symm hxx), tr_of_ne (Ne.symm hu'y) hyx']] at t₁
          have hy' : y ∉ (PJ.mk ((u', A') :: Γ) Δ (P.swap u u') z C).names :=
            not_mem_unr1 (not_mem_sub (P' := .nil) (C' := C) hy hΔΞ hyz) hu'y
          obtain ⟨A, B, rfl, ⟨d''⟩⟩ := ih d' (by omega) hΔ t₁ hy'
          obtain ⟨d'''⟩ := d''.bangL_swap (Ξ := (y, A) :: (x, B) :: Δ₀) (P' := P) (x := x') (by pc [hΔ₀])
            (nodup_cons2 hp w hy)
          rw [swap_swap] at d'''
          exact ⟨A, B, rfl, ⟨d'''⟩⟩
    | @bangR Γ Q x' y' A' w d =>
      obtain ⟨_, e, -⟩ := t'.rep_inv
      cases e
      exact absurd hxD (by simp)
    | @plusL Γ Ξ P Q z C x' A' B' Δ h w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
    | @withL₂ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; cases e
    | @withR Γ Ξ P Q x' A' B' w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
    | @withL₁ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; cases e
    | @plusR₁ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; cases e
    | @plusR₂ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; cases e
    | @equiv Γ Δ P Q z C e d =>
      simp only [Typ.size] at hs
      obtain ⟨R', t₁, eR⟩ := Trans.of_scong e t'
      obtain ⟨A, B, eD, ⟨d'⟩⟩ := ih d (by omega) hp t₁ hy
      exact ⟨A, B, eD, ⟨.equiv eR.symm d'⟩⟩

/-! ## A client selects on `x : A & B`, or offers a case on `x : A ⊕ B` -/

theorem cli_sel_aux : ∀ (n : Nat) {j : PJ} (t : Typ j), t.size ≤ n →
    ∀ {x : Name} {D : Form} {Δ₀ : List Hyp} {l : Bool} {R : Proc},
    j.lin.Perm ((x, D) :: Δ₀) → Trans j.proc (.sel x l) R →
    ∃ A B, D = A & B ∧ Nonempty (Typ ⟨j.unr, (x, cond l A B) :: Δ₀, R, j.chan, j.goal⟩) := by
  intro n
  induction n with
  | zero => intro j t hs; exact absurd t.size_pos (by omega)
  | succ n ih =>
    intro j t hs x D Δ₀ l R hp t'
    have hxD : (x, D) ∈ j.lin := hp.symm.subset (List.mem_cons_self ..)
    cases t with
    | @oneL Γ Ξ P z C x' Δ h w d =>
      simp only [Typ.size] at hs
      by_cases hxx : x' = x
      · subst hxx
        exact absurd (d.fn_names (t'.subj_fn rfl)) (head_not_mem h w)
      · obtain ⟨Δ₂, hΔ, hΔ₀⟩ := perm_cons_cons_ne (h.symm.trans hp) (fun e => hxx (congrArg Prod.fst e))
        obtain ⟨A, B, eD, ⟨d'⟩⟩ := ih d (by omega) hΔ t'
        exact ⟨A, B, eD, ⟨.oneL x' ((x, cond l A B) :: Δ₂) (by pc [hΔ₀]) (nodup_repl1 hp w) d'⟩⟩
    | oneR w => exact absurd (perm_nil_eq' hp.symm) (List.cons_ne_nil _ _)
    | @tensorL Γ Ξ P z C x' y' A' B' Δ h w d =>
      obtain ⟨v, e, -⟩ := t'.inp_inv; cases e
    | @tensorR Γ Ξ P Q x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @lolliL Γ Ξ P Q z C x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @lolliR Γ Ξ P x' y' A' B' w d =>
      obtain ⟨v, e, -⟩ := t'.inp_inv; cases e
    | @cut Γ Ξ P₁ P₂ z C x₀ A₀ Δ₁ Δ₂ h w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      have hx₀x : x₀ ≠ x := fun e => fr (e ▸ mem_names_lin hxD)
      have hxΓ : ∀ A, (x, A) ∉ Γ := fun A hm => unr_not_lin w hm hxD
      rcases t'.nu_inv2 (by simp only [Label.names, List.mem_singleton]; exact hx₀x) with
        ⟨R₀, t₂, hR⟩ | ⟨_, _, _, e, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, hQ, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨D', hD'⟩ := lin_of_names (d₁.fn_names (t₃.subj_fn rfl)) hxΓ (Ne.symm hx₀x)
          obtain rfl := lin_unique w hxD (h.symm.subset (List.mem_append_left _ hD'))
          obtain ⟨Δ₁e, hΔ₁⟩ : ∃ L, Δ₁.Perm ((x, D) :: L) := ⟨_, perm_cons_erase' hD'⟩
          obtain ⟨A, B, rfl, ⟨d₁'⟩⟩ := ih d₁ (by omega) hΔ₁ t₃
          refine ⟨A, B, rfl, ⟨.equiv ?_ (.cut x₀ A₀ ((x, cond l A B) :: Δ₁e) Δ₂
            (by pc [h, hΔ₁, hp]) (nodup_repl1 hp w) (not_mem_repl1 hp fr) d₁' d₂)⟩⟩
          exact .symm (.trans (.alpha hR) (.nu x₀ (.par (.refl _) (.alpha hQ.symm))))
        · obtain ⟨D', hD'⟩ := lin_of_names (d₂.fn_names (t₃.subj_fn rfl)) hxΓ (lin_ne_chan w hxD)
          rcases List.mem_cons.1 hD' with e | hD'
          · cases e; exact absurd rfl hx₀x
          obtain rfl := lin_unique w hxD (h.symm.subset (List.mem_append_right _ hD'))
          obtain ⟨Δ₂e, hΔ₂⟩ : ∃ L, Δ₂.Perm ((x, D) :: L) := ⟨_, perm_cons_erase' hD'⟩
          obtain ⟨A, B, rfl, ⟨d₂'⟩⟩ := ih d₂ (by omega)
            (show ((x₀, A₀) :: Δ₂).Perm ((x, D) :: (x₀, A₀) :: Δ₂e) by pc [hΔ₂]) t₃
          obtain ⟨d₂''⟩ := d₂'.perm_lin' (Ξ' := (x₀, A₀) :: (x, cond l A B) :: Δ₂e) (by pc [])
          refine ⟨A, B, rfl, ⟨.equiv ?_ (.cut x₀ A₀ Δ₁ ((x, cond l A B) :: Δ₂e)
            (by pc [h, hΔ₂, hp]) (nodup_repl1 hp w) (not_mem_repl1 hp fr) d₁ d₂'')⟩⟩
          exact .symm (.trans (.alpha hR) (.nu x₀ (.par (.alpha hP.symm) (.refl _))))
        all_goals cases e
      · cases e
    | @cutU Γ Ξ P₁ P₂ z C u₀ y₀ A₀ w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      have hu₀x : u₀ ≠ x := fun e => fr (e ▸ mem_names_lin hxD)
      rcases t'.nu_inv2 (by simp only [Label.names, List.mem_singleton]; exact hu₀x) with
        ⟨R₀, t₂, hR⟩ | ⟨_, _, _, e, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, -, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨_, e, -⟩ := t₃.rep_inv; cases e
        · obtain ⟨A, B, rfl, ⟨d₂'⟩⟩ := ih d₂ (by omega) hp t₃
          refine ⟨A, B, rfl, ⟨.equiv ?_ (.cutU u₀ y₀ A₀ (nodup_repl1 hp w)
            (not_mem_repl1 hp fr) d₁ d₂')⟩⟩
          exact .symm (.trans (.alpha hR) (.nu u₀ (.par (.alpha hP.symm) (.refl _))))
        all_goals cases e
      · cases e
    | @copy Γ Ξ P z C u y' A' hΓ w fr d =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @bangL Γ Ξ P P' z C x' u A' Δ h hb hr w d =>
      simp only [Typ.size] at hs
      subst hr
      by_cases hxx : x' = x
      · subst hxx
        have t₁ := t'.rename_pull (bangL_hf h w d) hb
        obtain ⟨b, e⟩ := (d.label t₁).2 u A' (by simp [Label.swap, Label.subj, tr_right])
          (List.mem_cons_self ..)
        simp [Label.swap] at e
      · obtain ⟨Δ₂, hΔ, hΔ₀⟩ := perm_cons_cons_ne (h.symm.trans hp) (fun e => hxx (congrArg Prod.fst e))
        have hxu : x ≠ u := by
          intro e; subst e
          exact unr_not_lin d.nodup (List.mem_cons_self ..) (hΔ.symm.subset (List.mem_cons_self ..))
        have t₁ := t'.rename_pull (bangL_hf h w d) hb
        rw [show (Label.sel x l).swap u x' = .sel x l by
          simp [Label.swap, tr_of_ne hxu (Ne.symm hxx)]] at t₁
        obtain ⟨A, B, rfl, ⟨d'⟩⟩ := ih d (by omega) hΔ t₁
        obtain ⟨d''⟩ := d'.bangL_swap (Ξ := (x, cond l A B) :: Δ₀) (P' := P) (x := x')
          (by pc [hΔ₀]) (nodup_repl1 hp w)
        rw [swap_swap] at d''
        exact ⟨A, B, rfl, ⟨d''⟩⟩
    | @bangR Γ Q x' y' A' w d =>
      obtain ⟨_, e, -⟩ := t'.rep_inv; cases e
    | @plusL Γ Ξ P Q z C x' A' B' Δ h w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
    | @withL₂ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, hR⟩ := t'.inr_inv
      cases e
      obtain rfl := lin_unique w hxD (h.symm.subset (List.mem_cons_self ..))
      obtain ⟨d'⟩ := d.perm_lin' (((List.perm_cons _).1 (h.symm.trans hp)).cons (x, B'))
      exact ⟨A', B', rfl, ⟨.equiv (.alpha hR) d'⟩⟩
    | @withR Γ Ξ P Q x' A' B' w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
    | @withL₁ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, hR⟩ := t'.inl_inv
      cases e
      obtain rfl := lin_unique w hxD (h.symm.subset (List.mem_cons_self ..))
      obtain ⟨d'⟩ := d.perm_lin' (((List.perm_cons _).1 (h.symm.trans hp)).cons (x, A'))
      exact ⟨A', B', rfl, ⟨.equiv (.alpha hR) d'⟩⟩
    | @plusR₁ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; cases e; exact absurd rfl (lin_ne_chan w hxD)
    | @plusR₂ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; cases e; exact absurd rfl (lin_ne_chan w hxD)
    | @equiv Γ Δ P Q z C e d =>
      simp only [Typ.size] at hs
      obtain ⟨R', t₁, eR⟩ := Trans.of_scong e t'
      obtain ⟨A, B, eD, ⟨d'⟩⟩ := ih d (by omega) hp t₁
      exact ⟨A, B, eD, ⟨.equiv eR.symm d'⟩⟩

theorem cli_bra_aux : ∀ (n : Nat) {j : PJ} (t : Typ j), t.size ≤ n →
    ∀ {x : Name} {D : Form} {Δ₀ : List Hyp} {l : Bool} {R : Proc},
    j.lin.Perm ((x, D) :: Δ₀) → Trans j.proc (.bra x l) R →
    ∃ A B, D = A ⊕ B ∧ Nonempty (Typ ⟨j.unr, (x, cond l A B) :: Δ₀, R, j.chan, j.goal⟩) := by
  intro n
  induction n with
  | zero => intro j t hs; exact absurd t.size_pos (by omega)
  | succ n ih =>
    intro j t hs x D Δ₀ l R hp t'
    have hxD : (x, D) ∈ j.lin := hp.symm.subset (List.mem_cons_self ..)
    cases t with
    | @oneL Γ Ξ P z C x' Δ h w d =>
      simp only [Typ.size] at hs
      by_cases hxx : x' = x
      · subst hxx
        exact absurd (d.fn_names (t'.subj_fn rfl)) (head_not_mem h w)
      · obtain ⟨Δ₂, hΔ, hΔ₀⟩ := perm_cons_cons_ne (h.symm.trans hp) (fun e => hxx (congrArg Prod.fst e))
        obtain ⟨A, B, eD, ⟨d'⟩⟩ := ih d (by omega) hΔ t'
        exact ⟨A, B, eD, ⟨.oneL x' ((x, cond l A B) :: Δ₂) (by pc [hΔ₀]) (nodup_repl1 hp w) d'⟩⟩
    | oneR w => exact absurd (perm_nil_eq' hp.symm) (List.cons_ne_nil _ _)
    | @tensorL Γ Ξ P z C x' y' A' B' Δ h w d =>
      obtain ⟨v, e, -⟩ := t'.inp_inv; cases e
    | @tensorR Γ Ξ P Q x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @lolliL Γ Ξ P Q z C x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @lolliR Γ Ξ P x' y' A' B' w d =>
      obtain ⟨v, e, -⟩ := t'.inp_inv; cases e
    | @cut Γ Ξ P₁ P₂ z C x₀ A₀ Δ₁ Δ₂ h w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      have hx₀x : x₀ ≠ x := fun e => fr (e ▸ mem_names_lin hxD)
      have hxΓ : ∀ A, (x, A) ∉ Γ := fun A hm => unr_not_lin w hm hxD
      rcases t'.nu_inv2 (by simp only [Label.names, List.mem_singleton]; exact hx₀x) with
        ⟨R₀, t₂, hR⟩ | ⟨_, _, _, e, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, hQ, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨D', hD'⟩ := lin_of_names (d₁.fn_names (t₃.subj_fn rfl)) hxΓ (Ne.symm hx₀x)
          obtain rfl := lin_unique w hxD (h.symm.subset (List.mem_append_left _ hD'))
          obtain ⟨Δ₁e, hΔ₁⟩ : ∃ L, Δ₁.Perm ((x, D) :: L) := ⟨_, perm_cons_erase' hD'⟩
          obtain ⟨A, B, rfl, ⟨d₁'⟩⟩ := ih d₁ (by omega) hΔ₁ t₃
          refine ⟨A, B, rfl, ⟨.equiv ?_ (.cut x₀ A₀ ((x, cond l A B) :: Δ₁e) Δ₂
            (by pc [h, hΔ₁, hp]) (nodup_repl1 hp w) (not_mem_repl1 hp fr) d₁' d₂)⟩⟩
          exact .symm (.trans (.alpha hR) (.nu x₀ (.par (.refl _) (.alpha hQ.symm))))
        · obtain ⟨D', hD'⟩ := lin_of_names (d₂.fn_names (t₃.subj_fn rfl)) hxΓ (lin_ne_chan w hxD)
          rcases List.mem_cons.1 hD' with e | hD'
          · cases e; exact absurd rfl hx₀x
          obtain rfl := lin_unique w hxD (h.symm.subset (List.mem_append_right _ hD'))
          obtain ⟨Δ₂e, hΔ₂⟩ : ∃ L, Δ₂.Perm ((x, D) :: L) := ⟨_, perm_cons_erase' hD'⟩
          obtain ⟨A, B, rfl, ⟨d₂'⟩⟩ := ih d₂ (by omega)
            (show ((x₀, A₀) :: Δ₂).Perm ((x, D) :: (x₀, A₀) :: Δ₂e) by pc [hΔ₂]) t₃
          obtain ⟨d₂''⟩ := d₂'.perm_lin' (Ξ' := (x₀, A₀) :: (x, cond l A B) :: Δ₂e) (by pc [])
          refine ⟨A, B, rfl, ⟨.equiv ?_ (.cut x₀ A₀ Δ₁ ((x, cond l A B) :: Δ₂e)
            (by pc [h, hΔ₂, hp]) (nodup_repl1 hp w) (not_mem_repl1 hp fr) d₁ d₂'')⟩⟩
          exact .symm (.trans (.alpha hR) (.nu x₀ (.par (.alpha hP.symm) (.refl _))))
        all_goals cases e
      · cases e
    | @cutU Γ Ξ P₁ P₂ z C u₀ y₀ A₀ w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      have hu₀x : u₀ ≠ x := fun e => fr (e ▸ mem_names_lin hxD)
      rcases t'.nu_inv2 (by simp only [Label.names, List.mem_singleton]; exact hu₀x) with
        ⟨R₀, t₂, hR⟩ | ⟨_, _, _, e, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, -, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨_, e, -⟩ := t₃.rep_inv; cases e
        · obtain ⟨A, B, rfl, ⟨d₂'⟩⟩ := ih d₂ (by omega) hp t₃
          refine ⟨A, B, rfl, ⟨.equiv ?_ (.cutU u₀ y₀ A₀ (nodup_repl1 hp w)
            (not_mem_repl1 hp fr) d₁ d₂')⟩⟩
          exact .symm (.trans (.alpha hR) (.nu u₀ (.par (.alpha hP.symm) (.refl _))))
        all_goals cases e
      · cases e
    | @copy Γ Ξ P z C u y' A' hΓ w fr d =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @bangL Γ Ξ P P' z C x' u A' Δ h hb hr w d =>
      simp only [Typ.size] at hs
      subst hr
      by_cases hxx : x' = x
      · subst hxx
        have t₁ := t'.rename_pull (bangL_hf h w d) hb
        obtain ⟨b, e⟩ := (d.label t₁).2 u A' (by simp [Label.swap, Label.subj, tr_right])
          (List.mem_cons_self ..)
        simp [Label.swap] at e
      · obtain ⟨Δ₂, hΔ, hΔ₀⟩ := perm_cons_cons_ne (h.symm.trans hp) (fun e => hxx (congrArg Prod.fst e))
        have hxu : x ≠ u := by
          intro e; subst e
          exact unr_not_lin d.nodup (List.mem_cons_self ..) (hΔ.symm.subset (List.mem_cons_self ..))
        have t₁ := t'.rename_pull (bangL_hf h w d) hb
        rw [show (Label.bra x l).swap u x' = .bra x l by
          simp [Label.swap, tr_of_ne hxu (Ne.symm hxx)]] at t₁
        obtain ⟨A, B, rfl, ⟨d'⟩⟩ := ih d (by omega) hΔ t₁
        obtain ⟨d''⟩ := d'.bangL_swap (Ξ := (x, cond l A B) :: Δ₀) (P' := P) (x := x')
          (by pc [hΔ₀]) (nodup_repl1 hp w)
        rw [swap_swap] at d''
        exact ⟨A, B, rfl, ⟨d''⟩⟩
    | @bangR Γ Q x' y' A' w d =>
      obtain ⟨_, e, -⟩ := t'.rep_inv; cases e
    | @plusL Γ Ξ P Q z C x' A' B' Δ h w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, hR⟩ | ⟨e, hR⟩
      · cases e
        obtain rfl := lin_unique w hxD (h.symm.subset (List.mem_cons_self ..))
        obtain ⟨d'⟩ := d₁.perm_lin' (((List.perm_cons _).1 (h.symm.trans hp)).cons (x, A'))
        exact ⟨A', B', rfl, ⟨.equiv (.alpha hR) d'⟩⟩
      · cases e
        obtain rfl := lin_unique w hxD (h.symm.subset (List.mem_cons_self ..))
        obtain ⟨d'⟩ := d₂.perm_lin' (((List.perm_cons _).1 (h.symm.trans hp)).cons (x, B'))
        exact ⟨A', B', rfl, ⟨.equiv (.alpha hR) d'⟩⟩
    | @withL₂ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; cases e
    | @withR Γ Ξ P Q x' A' B' w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> (cases e; exact absurd rfl (lin_ne_chan w hxD))
    | @withL₁ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; cases e
    | @plusR₁ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; cases e
    | @plusR₂ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; cases e
    | @equiv Γ Δ P Q z C e d =>
      simp only [Typ.size] at hs
      obtain ⟨R', t₁, eR⟩ := Trans.of_scong e t'
      obtain ⟨A, B, eD, ⟨d'⟩⟩ := ih d (by omega) hp t₁
      exact ⟨A, B, eD, ⟨.equiv eR.symm d'⟩⟩

/-! ## A provider selects on `x : A ⊕ B`, or offers a case on `x : A & B` -/

theorem chan_not_mem_cut {Γ Ξ Δ₁ : List Hyp} {P P₁ : Proc} {x₀ z : Name} {C A₀ : Form}
    (h : ∀ p ∈ Δ₁, p ∈ Ξ) (w : (PJ.mk Γ Ξ P z C).names.Nodup) (fr : x₀ ∉ (PJ.mk Γ Ξ P z C).names) :
    z ∉ (PJ.mk Γ Δ₁ P₁ x₀ A₀).names :=
  not_mem_names_of (fun p hm e => unr_ne_chan w (A := p.2) (e ▸ hm) rfl)
    (fun p hm e => lin_ne_chan w (A := p.2) (e ▸ h p hm) rfl) (fun e => fr (e ▸ mem_names_chan))

theorem prov_sel_aux : ∀ (n : Nat) {j : PJ} (t : Typ j), t.size ≤ n →
    ∀ {l : Bool} {R : Proc} {A B : Form}, j.goal = A ⊕ B → Trans j.proc (.sel j.chan l) R →
    Nonempty (Typ ⟨j.unr, j.lin, R, j.chan, cond l A B⟩) := by
  intro n
  induction n with
  | zero => intro j t hs; exact absurd t.size_pos (by omega)
  | succ n ih =>
    intro j t hs l R A B hg t'
    cases t with
    | @oneL Γ Ξ P z C x' Δ h w d =>
      simp only [Typ.size] at hs
      obtain ⟨d'⟩ := ih d (by omega) hg t'
      exact ⟨.oneL x' Δ h w d'⟩
    | oneR w => exact t'.nil_inv.elim
    | @tensorL Γ Ξ P z C x' y' A' B' Δ h w d =>
      obtain ⟨v, e, -⟩ := t'.inp_inv; cases e
    | @tensorR Γ Ξ P Q x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @lolliL Γ Ξ P Q z C x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @lolliR Γ Ξ P x' y' A' B' w d =>
      obtain ⟨v, e, -⟩ := t'.inp_inv; cases e
    | @cut Γ Ξ P₁ P₂ z C x₀ A₀ Δ₁ Δ₂ h w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      have hx₀z : x₀ ≠ z := fun e => fr (e ▸ mem_names_chan)
      rcases t'.nu_inv2 (by simp only [Label.names, List.mem_singleton]; exact hx₀z) with
        ⟨R₀, t₂, hR⟩ | ⟨_, _, _, e, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, hQ, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · exact absurd (d₁.fn_names (t₃.subj_fn rfl))
            (chan_not_mem_cut (fun p hm => h.symm.subset (List.mem_append_left _ hm)) w fr)
        · obtain ⟨d₂'⟩ := ih d₂ (by omega) hg t₃
          exact ⟨.equiv (.symm (.trans (.alpha hR) (.nu x₀ (.par (.alpha hP.symm) (.refl _)))))
            (.cut x₀ A₀ Δ₁ Δ₂ h w fr d₁ d₂')⟩
        all_goals cases e
      · cases e
    | @cutU Γ Ξ P₁ P₂ z C u₀ y₀ A₀ w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      have hu₀z : u₀ ≠ z := fun e => fr (e ▸ mem_names_chan)
      rcases t'.nu_inv2 (by simp only [Label.names, List.mem_singleton]; exact hu₀z) with
        ⟨R₀, t₂, hR⟩ | ⟨_, _, _, e, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, -, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨_, e, -⟩ := t₃.rep_inv; cases e
        · obtain ⟨d₂'⟩ := ih d₂ (by omega) hg t₃
          exact ⟨.equiv (.symm (.trans (.alpha hR) (.nu u₀ (.par (.alpha hP.symm) (.refl _)))))
            (.cutU u₀ y₀ A₀ w fr d₁ d₂')⟩
        all_goals cases e
      · cases e
    | @copy Γ Ξ P z C u y' A' hΓ w fr d =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @bangL Γ Ξ P P' z C x' u A' Δ h hb hr w d =>
      simp only [Typ.size] at hs
      subst hr
      have hzu : z ≠ u := by
        intro e; subst e
        exact unr_ne_chan d.nodup (List.mem_cons_self ..) rfl
      have hzx : z ≠ x' := fun e => lin_ne_chan w (h.symm.subset (List.mem_cons_self ..)) e.symm
      have t₁ := t'.rename_pull (bangL_hf h w d) hb
      rw [show (Label.sel z l).swap u x' = .sel z l by
        simp [Label.swap, tr_of_ne hzu hzx]] at t₁
      obtain ⟨d'⟩ := ih d (by omega) hg t₁
      obtain ⟨d''⟩ := d'.bangL_swap (P' := P) (x := x') h w
      rw [swap_swap] at d''
      exact ⟨d''⟩
    | @bangR Γ Q x' y' A' w d =>
      obtain ⟨_, e, -⟩ := t'.rep_inv; cases e
    | @plusL Γ Ξ P Q z C x' A' B' Δ h w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
    | @withL₂ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; injection e with e1
      exact absurd e1.symm (lin_ne_chan w (h.symm.subset (List.mem_cons_self ..)))
    | @withR Γ Ξ P Q x' A' B' w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
    | @withL₁ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; injection e with e1
      exact absurd e1.symm (lin_ne_chan w (h.symm.subset (List.mem_cons_self ..)))
    | @plusR₁ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, hR⟩ := t'.inl_inv; cases e; cases hg
      exact ⟨.equiv (.alpha hR) d⟩
    | @plusR₂ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, hR⟩ := t'.inr_inv; cases e; cases hg
      exact ⟨.equiv (.alpha hR) d⟩
    | @equiv Γ Δ P Q z C e d =>
      simp only [Typ.size] at hs
      obtain ⟨R', t₁, eR⟩ := Trans.of_scong e t'
      obtain ⟨d'⟩ := ih d (by omega) hg t₁
      exact ⟨.equiv eR.symm d'⟩

theorem prov_bra_aux : ∀ (n : Nat) {j : PJ} (t : Typ j), t.size ≤ n →
    ∀ {l : Bool} {R : Proc} {A B : Form}, j.goal = A & B → Trans j.proc (.bra j.chan l) R →
    Nonempty (Typ ⟨j.unr, j.lin, R, j.chan, cond l A B⟩) := by
  intro n
  induction n with
  | zero => intro j t hs; exact absurd t.size_pos (by omega)
  | succ n ih =>
    intro j t hs l R A B hg t'
    cases t with
    | @oneL Γ Ξ P z C x' Δ h w d =>
      simp only [Typ.size] at hs
      obtain ⟨d'⟩ := ih d (by omega) hg t'
      exact ⟨.oneL x' Δ h w d'⟩
    | oneR w => exact t'.nil_inv.elim
    | @tensorL Γ Ξ P z C x' y' A' B' Δ h w d =>
      obtain ⟨v, e, -⟩ := t'.inp_inv; cases e
    | @tensorR Γ Ξ P Q x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @lolliL Γ Ξ P Q z C x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @lolliR Γ Ξ P x' y' A' B' w d =>
      obtain ⟨v, e, -⟩ := t'.inp_inv; cases e
    | @cut Γ Ξ P₁ P₂ z C x₀ A₀ Δ₁ Δ₂ h w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      have hx₀z : x₀ ≠ z := fun e => fr (e ▸ mem_names_chan)
      rcases t'.nu_inv2 (by simp only [Label.names, List.mem_singleton]; exact hx₀z) with
        ⟨R₀, t₂, hR⟩ | ⟨_, _, _, e, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, hQ, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · exact absurd (d₁.fn_names (t₃.subj_fn rfl))
            (chan_not_mem_cut (fun p hm => h.symm.subset (List.mem_append_left _ hm)) w fr)
        · obtain ⟨d₂'⟩ := ih d₂ (by omega) hg t₃
          exact ⟨.equiv (.symm (.trans (.alpha hR) (.nu x₀ (.par (.alpha hP.symm) (.refl _)))))
            (.cut x₀ A₀ Δ₁ Δ₂ h w fr d₁ d₂')⟩
        all_goals cases e
      · cases e
    | @cutU Γ Ξ P₁ P₂ z C u₀ y₀ A₀ w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      have hu₀z : u₀ ≠ z := fun e => fr (e ▸ mem_names_chan)
      rcases t'.nu_inv2 (by simp only [Label.names, List.mem_singleton]; exact hu₀z) with
        ⟨R₀, t₂, hR⟩ | ⟨_, _, _, e, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, -, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨_, e, -⟩ := t₃.rep_inv; cases e
        · obtain ⟨d₂'⟩ := ih d₂ (by omega) hg t₃
          exact ⟨.equiv (.symm (.trans (.alpha hR) (.nu u₀ (.par (.alpha hP.symm) (.refl _)))))
            (.cutU u₀ y₀ A₀ w fr d₁ d₂')⟩
        all_goals cases e
      · cases e
    | @copy Γ Ξ P z C u y' A' hΓ w fr d =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @bangL Γ Ξ P P' z C x' u A' Δ h hb hr w d =>
      simp only [Typ.size] at hs
      subst hr
      have hzu : z ≠ u := by
        intro e; subst e
        exact unr_ne_chan d.nodup (List.mem_cons_self ..) rfl
      have hzx : z ≠ x' := fun e => lin_ne_chan w (h.symm.subset (List.mem_cons_self ..)) e.symm
      have t₁ := t'.rename_pull (bangL_hf h w d) hb
      rw [show (Label.bra z l).swap u x' = .bra z l by
        simp [Label.swap, tr_of_ne hzu hzx]] at t₁
      obtain ⟨d'⟩ := ih d (by omega) hg t₁
      obtain ⟨d''⟩ := d'.bangL_swap (P' := P) (x := x') h w
      rw [swap_swap] at d''
      exact ⟨d''⟩
    | @bangR Γ Q x' y' A' w d =>
      obtain ⟨_, e, -⟩ := t'.rep_inv; cases e
    | @plusL Γ Ξ P Q z C x' A' B' Δ h w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;>
        (injection e with e1; exact absurd e1.symm (lin_ne_chan w (h.symm.subset (List.mem_cons_self ..))))
    | @withL₂ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; cases e
    | @withR Γ Ξ P Q x' A' B' w d₁ d₂ =>
      cases hg
      rcases t'.case_inv with ⟨e, hR⟩ | ⟨e, hR⟩
      · cases e; exact ⟨.equiv (.alpha hR) d₁⟩
      · cases e; exact ⟨.equiv (.alpha hR) d₂⟩
    | @withL₁ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; cases e
    | @plusR₁ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; cases e
    | @plusR₂ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; cases e
    | @equiv Γ Δ P Q z C e d =>
      simp only [Typ.size] at hs
      obtain ⟨R', t₁, eR⟩ := Trans.of_scong e t'
      obtain ⟨d'⟩ := ih d (by omega) hg t₁
      exact ⟨.equiv eR.symm d'⟩

/-! ## A copy of an unrestricted name (CPT Lemma A.1.12 and the Tcopy case) -/

theorem copy_aux : ∀ (n : Nat) {j : PJ} (t : Typ j), t.size ≤ n →
    ∀ {u : Name} {A : Form} {y : Name} {R : Proc},
    (u, A) ∈ j.unr → Trans j.proc (.bout u y) R → y ∉ j.names →
    Nonempty (Typ ⟨j.unr, (y, A) :: j.lin, R, j.chan, j.goal⟩) := by
  intro n
  induction n with
  | zero => intro j t hs; exact absurd t.size_pos (by omega)
  | succ n ih =>
    intro j t hs u A y R hu t' hy
    cases t with
    | @oneL Γ Ξ P z C x' Δ h w d =>
      simp only [Typ.size] at hs
      have hy' : y ∉ (PJ.mk Γ Δ P z C).names :=
        not_mem_sub hy (fun p hm => h.symm.subset (List.mem_cons_of_mem _ hm)) (ne_names hy).2.2
      obtain ⟨d'⟩ := ih d (by omega) hu t' hy'
      exact ⟨.oneL x' ((y, A) :: Δ) (by pc [h]) (nodup_add1 w hy) d'⟩
    | oneR w => exact t'.nil_inv.elim
    | @tensorL Γ Ξ P z C x' y' A' B' Δ h w d =>
      obtain ⟨v, e, -⟩ := t'.inp_inv; cases e
    | @tensorR Γ Ξ P Q x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv
      injection e with e1
      exact absurd e1 (unr_ne_chan w hu)
    | @lolliL Γ Ξ P Q z C x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv
      injection e with e1
      subst e1
      exact (unr_not_lin w hu (h.symm.subset (List.mem_cons_self ..))).elim
    | @lolliR Γ Ξ P x' y' A' B' w d =>
      obtain ⟨v, e, -⟩ := t'.inp_inv; cases e
    | @cut Γ Ξ P₁ P₂ z C x₀ A₀ Δ₁ Δ₂ h w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      obtain ⟨v, hv, hvn, hvfn⟩ := fresh_cut [y] (Γ := Γ) (Ξ := Ξ) (P₁ := P₁) (P₂ := P₂) (x₀ := x₀)
        (z := z) (C := C)
      have hvy : v ≠ y := hv y (by simp)
      have hvu : v ≠ u := fun e => hvn (e ▸ mem_names_unr hu)
      obtain ⟨d₁', d₂', s₁, s₂⟩ := cut_rename d₁ d₂ h fr hvn
      have t₁ : Trans (.nu v (P₁.swap x₀ v ∣ P₂.swap x₀ v)) (.bout u y) R :=
        Trans.of_alpha (.symm (.nu_rn x₀ v _ hvfn)) t'
      have hyz := (ne_names hy).2.2
      rcases t₁.nu_inv2 (not_mem_names_bout hvu hvy) with
        ⟨R₀, t₂, hR⟩ | ⟨a, w', R₁, -, t₂, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, hQ, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · have hy₁ : y ∉ (PJ.mk Γ Δ₁ (P₁.swap x₀ v) v A₀).names :=
            not_mem_sub hy (fun p hm => h.symm.subset (List.mem_append_left _ hm)) hvy
          obtain ⟨d₁''⟩ := ih d₁' (by omega) hu t₃ hy₁
          refine ⟨.equiv ?_ (.cut v A₀ ((y, A) :: Δ₁) Δ₂ (by pc [h]) (nodup_add1 w hy)
            (not_mem_add1 hvn hvy) d₁'' d₂')⟩
          exact .symm (.trans (.alpha hR) (.nu v (.par (.refl _) (.alpha hQ.symm))))
        · have hy₂ : y ∉ (PJ.mk Γ ((v, A₀) :: Δ₂) (P₂.swap x₀ v) z C).names :=
            not_mem_sub1 hy (fun p hm => h.symm.subset (List.mem_append_right _ hm)) hyz hvy
          obtain ⟨d₂''⟩ := ih d₂' (by omega) hu t₃ hy₂
          obtain ⟨d₂'''⟩ := d₂''.perm_lin' (Ξ' := (v, A₀) :: (y, A) :: Δ₂) (by pc [])
          refine ⟨.equiv ?_ (.cut v A₀ Δ₁ ((y, A) :: Δ₂) (by pc [h]) (nodup_add1 w hy)
            (not_mem_add1 hvn hvy) d₁' d₂''')⟩
          exact .symm (.trans (.alpha hR) (.nu v (.par (.alpha hP.symm) (.refl _))))
        all_goals cases e
      · rcases t₂.par_inv with ⟨_, _, t₃, -⟩ | ⟨_, _, t₃, -⟩ | ⟨_, _, _, _, e, -⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · exact absurd rfl ((d₁'.label t₃).1 a v)
        · exact absurd rfl ((d₂'.label t₃).1 a v)
        all_goals cases e
    | @cutU Γ Ξ P₁ P₂ z C u₀ y₀ A₀ w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      obtain ⟨v, hv, hvn, hvfn⟩ := fresh_cutU [y] (Γ := Γ) (Ξ := Ξ) (P₁ := P₁) (P₂ := P₂)
        (u₀ := u₀) (y₀ := y₀) (z := z) (C := C)
      have hvy : v ≠ y := hv y (by simp)
      have hvu : v ≠ u := fun e => hvn (e ▸ mem_names_unr hu)
      obtain ⟨d₁', d₂', s₁, s₂⟩ := cutU_rename d₁ d₂ fr hvn
      have t₁ := Trans.of_alpha (alpha_cutU_rename hvfn).symm t'
      rcases t₁.nu_inv2 (not_mem_names_bout hvu hvy) with
        ⟨R₀, t₂, hR⟩ | ⟨a, w', R₁, -, t₂, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, -, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨_, e, -⟩ := t₃.rep_inv; cases e
        · obtain ⟨d₂''⟩ := ih d₂' (by omega) (List.mem_cons_of_mem _ hu) t₃ (not_mem_unr1 hy hvy)
          refine ⟨.equiv ?_ (.cutU v (tr u₀ v y₀) A₀ (nodup_add1 w hy) (not_mem_add1 hvn hvy)
            d₁' d₂'')⟩
          exact .symm (.trans (.alpha hR) (.nu v (.par (.alpha hP.symm) (.refl _))))
        all_goals cases e
      · rcases t₂.par_inv with ⟨_, _, t₃, -⟩ | ⟨_, _, t₃, -⟩ | ⟨_, _, _, _, e, -⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨_, e, -⟩ := t₃.rep_inv; cases e
        · exact absurd rfl ((d₂'.label t₃).1 a v)
        all_goals cases e
    | @copy Γ Ξ P z C u' y' A' hΓ w fr d =>
      obtain ⟨v, R₁, e, hα, rfl⟩ := t'.bout_prefix_inv
      cases e
      obtain rfl := unr_unique w hu hΓ
      obtain ⟨d'⟩ := d.swap_hd (y := y) hy
      exact ⟨.equiv (.alpha (hα.swap y' y)) d'⟩
    | @bangL Γ Ξ P P' z C x' u' A' Δ h hb hr w d =>
      simp only [Typ.size] at hs
      subst hr
      have hx'Ξ : (x', !A') ∈ Ξ := h.symm.subset (List.mem_cons_self ..)
      have hyx' : y ≠ x' := fun e => hy (by rw [e]; exact mem_names_lin hx'Ξ)
      have hux' : u ≠ x' := fun e => unr_not_lin w hu (e ▸ hx'Ξ)
      have hΔΞ : ∀ p ∈ Δ, p ∈ Ξ := fun p hm => h.symm.subset (List.mem_cons_of_mem _ hm)
      have hyz := (ne_names hy).2.2
      by_cases hxu : x' = u'
      · subst hxu
        rw [rename_same] at t'
        have hy' : y ∉ (PJ.mk ((x', A') :: Γ) Δ P z C).names :=
          not_mem_unr1 (not_mem_sub (P' := .nil) (C' := C) hy hΔΞ hyz) (Ne.symm hyx')
        obtain ⟨d'⟩ := ih d (by omega) (List.mem_cons_of_mem _ hu) t' hy'
        obtain ⟨d''⟩ := d'.bangL_swap (Ξ := (y, A) :: Ξ) (P' := P) (x := x') (by pc [h])
          (nodup_add1 w hy)
        rw [swap_self] at d''
        exact ⟨d''⟩
      · obtain ⟨u'', hu'', hu''n, hu''P, hu''u⟩ := fresh_bangL [y] (Γ := Γ) (Ξ := Ξ) (P := P)
          (P' := P.rename x' u') (u := u') (z := z) (C := C)
        have hu''y : u'' ≠ y := hu'' y (by simp)
        have huu'' : u ≠ u'' := fun e => hu''n (e ▸ mem_names_unr hu)
        obtain ⟨d', s', hα, hb', hf'⟩ := bangL_rename h w hb d hxu hu''n hu''P hu''u
        have t₁ := (Trans.of_alpha hα.symm t').rename_pull (.inl hf') hb'
        rw [show (Label.bout u y).swap u'' x' = .bout u y by
          simp [Label.swap, tr_of_ne huu'' hux', tr_of_ne (Ne.symm hu''y) hyx']] at t₁
        have hy' : y ∉ (PJ.mk ((u'', A') :: Γ) Δ (P.swap u' u'') z C).names :=
          not_mem_unr1 (not_mem_sub (P' := .nil) (C' := C) hy hΔΞ hyz) hu''y
        obtain ⟨d''⟩ := ih d' (by omega) (List.mem_cons_of_mem _ hu) t₁ hy'
        obtain ⟨d'''⟩ := d''.bangL_swap (Ξ := (y, A) :: Ξ) (P' := P) (x := x') (by pc [h])
          (nodup_add1 w hy)
        rw [swap_swap] at d'''
        exact ⟨d'''⟩
    | @bangR Γ Q x' y' A' w d =>
      obtain ⟨_, e, -⟩ := t'.rep_inv; cases e
    | @plusL Γ Ξ P Q z C x' A' B' Δ h w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
    | @withL₂ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; cases e
    | @withR Γ Ξ P Q x' A' B' w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
    | @withL₁ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; cases e
    | @plusR₁ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; cases e
    | @plusR₂ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; cases e
    | @equiv Γ Δ P Q z C e d =>
      simp only [Typ.size] at hs
      obtain ⟨R', t₁, eR⟩ := Trans.of_scong e t'
      obtain ⟨d'⟩ := ih d (by omega) hu t₁ hy
      exact ⟨.equiv eR.symm d'⟩

/-! ## A provider receives on `x : A ⊸ B` (the provider half of CPT Lemma A.4) -/

theorem prov_inp_lolli_aux : ∀ (n : Nat) {j : PJ} (t : Typ j), t.size ≤ n →
    ∀ {y : Name} {R : Proc} {A B : Form}, j.goal = A ⊸ B →
    Trans j.proc (.inp j.chan y) R → y ∉ j.names →
    Nonempty (Typ ⟨j.unr, (y, A) :: j.lin, R, j.chan, B⟩) := by
  intro n
  induction n with
  | zero => intro j t hs; exact absurd t.size_pos (by omega)
  | succ n ih =>
    intro j t hs y R A B hg t' hy
    cases t with
    | @oneL Γ Ξ P z C x' Δ h w d =>
      simp only [Typ.size] at hs
      have hy' : y ∉ (PJ.mk Γ Δ P z C).names :=
        not_mem_sub hy (fun p hm => h.symm.subset (List.mem_cons_of_mem _ hm)) (ne_names hy).2.2
      obtain ⟨d'⟩ := ih d (by omega) hg t' hy'
      exact ⟨.oneL x' ((y, A) :: Δ) (by pc [h]) (nodup_add1 w hy) d'⟩
    | oneR w => exact t'.nil_inv.elim
    | @tensorL Γ Ξ P z C x' y' A' B' Δ h w d =>
      obtain ⟨v, e, -⟩ := t'.inp_inv
      injection e with e1
      exact absurd e1.symm (lin_ne_chan w (h.symm.subset (List.mem_cons_self ..)))
    | @tensorR Γ Ξ P Q x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @lolliL Γ Ξ P Q z C x' y' A' B' Δ Δ' h w fr d₁ d₂ =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @lolliR Γ Ξ P x' y' A' B' w d =>
      cases hg
      obtain ⟨v, e, hR⟩ := t'.inp_inv
      cases e
      have t₀ : Typ ⟨Γ, Ξ, .inp x' y' P, x', A ⊸ B⟩ := .lolliR w d
      have hyfn : y ∉ (Proc.nu y' P).fn := fun hm => hy (t₀.fn_names (mem_fn_inp.2 (.inr hm)))
      obtain ⟨d'⟩ := d.swap_hd (y := y) hy
      exact ⟨.equiv (hR hyfn).symm d'⟩
    | @cut Γ Ξ P₁ P₂ z C x₀ A₀ Δ₁ Δ₂ h w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      obtain ⟨v, hv, hvn, hvfn⟩ := fresh_cut [y] (Γ := Γ) (Ξ := Ξ) (P₁ := P₁) (P₂ := P₂) (x₀ := x₀)
        (z := z) (C := C)
      have hvy : v ≠ y := hv y (by simp)
      have hvz : v ≠ z := fun e => hvn (e ▸ mem_names_chan)
      obtain ⟨d₁', d₂', s₁, s₂⟩ := cut_rename d₁ d₂ h fr hvn
      have t₁ : Trans (.nu v (P₁.swap x₀ v ∣ P₂.swap x₀ v)) (.inp z y) R :=
        Trans.of_alpha (.symm (.nu_rn x₀ v _ hvfn)) t'
      have hyz := (ne_names hy).2.2
      rcases t₁.nu_inv2 (not_mem_names_inp hvz hvy) with ⟨R₀, t₂, hR⟩ | ⟨_, _, _, e, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, hQ, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · exact absurd (d₁'.fn_names (t₃.subj_fn rfl))
            (chan_not_mem_cut (fun p hm => h.symm.subset (List.mem_append_left _ hm)) w hvn)
        · have hy₂ : y ∉ (PJ.mk Γ ((v, A₀) :: Δ₂) (P₂.swap x₀ v) z C).names :=
            not_mem_sub1 hy (fun p hm => h.symm.subset (List.mem_append_right _ hm)) hyz hvy
          obtain ⟨d₂''⟩ := ih d₂' (by omega) hg t₃ hy₂
          obtain ⟨d₂'''⟩ := d₂''.perm_lin' (Ξ' := (v, A₀) :: (y, A) :: Δ₂) (by pc [])
          refine ⟨.equiv ?_ (.cut v A₀ Δ₁ ((y, A) :: Δ₂) (by pc [h]) (nodup_add1 w hy)
            (not_mem_add1 hvn hvy) d₁' d₂''')⟩
          exact .symm (.trans (.alpha hR) (.nu v (.par (.alpha hP.symm) (.refl _))))
        all_goals cases e
      · cases e
    | @cutU Γ Ξ P₁ P₂ z C u₀ y₀ A₀ w fr d₁ d₂ =>
      simp only [Typ.size] at hs
      obtain ⟨v, hv, hvn, hvfn⟩ := fresh_cutU [y] (Γ := Γ) (Ξ := Ξ) (P₁ := P₁) (P₂ := P₂)
        (u₀ := u₀) (y₀ := y₀) (z := z) (C := C)
      have hvy : v ≠ y := hv y (by simp)
      have hvz : v ≠ z := fun e => hvn (e ▸ mem_names_chan)
      obtain ⟨d₁', d₂', s₁, s₂⟩ := cutU_rename d₁ d₂ fr hvn
      have t₁ := Trans.of_alpha (alpha_cutU_rename hvfn).symm t'
      rcases t₁.nu_inv2 (not_mem_names_inp hvz hvy) with ⟨R₀, t₂, hR⟩ | ⟨_, _, _, e, -⟩
      · rcases t₂.par_inv with ⟨P₁', Q₀, t₃, -, -, rfl⟩ | ⟨P₀, P₂', t₃, -, hP, rfl⟩ |
          ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩
        · obtain ⟨_, e, -⟩ := t₃.rep_inv; injection e with e1; exact absurd e1 (Ne.symm hvz)
        · obtain ⟨d₂''⟩ := ih d₂' (by omega) hg t₃ (not_mem_unr1 hy hvy)
          refine ⟨.equiv ?_ (.cutU v (tr u₀ v y₀) A₀ (nodup_add1 w hy) (not_mem_add1 hvn hvy)
            d₁' d₂'')⟩
          exact .symm (.trans (.alpha hR) (.nu v (.par (.alpha hP.symm) (.refl _))))
        all_goals cases e
      · cases e
    | @copy Γ Ξ P z C u y' A' hΓ w fr d =>
      obtain ⟨v, R₁, e, -, -⟩ := t'.bout_prefix_inv; cases e
    | @bangL Γ Ξ P P' z C x' u A' Δ h hb hr w d =>
      simp only [Typ.size] at hs
      subst hr
      have hx'Ξ : (x', !A') ∈ Ξ := h.symm.subset (List.mem_cons_self ..)
      have hyx' : y ≠ x' := fun e => hy (by rw [e]; exact mem_names_lin hx'Ξ)
      have hzx' : z ≠ x' := fun e => lin_ne_chan w hx'Ξ e.symm
      have hΔΞ : ∀ p ∈ Δ, p ∈ Ξ := fun p hm => h.symm.subset (List.mem_cons_of_mem _ hm)
      have hyz := (ne_names hy).2.2
      by_cases hxu : x' = u
      · subst hxu
        rw [rename_same] at t'
        have hy' : y ∉ (PJ.mk ((x', A') :: Γ) Δ P z C).names :=
          not_mem_unr1 (not_mem_sub (P' := .nil) (C' := C) hy hΔΞ hyz) (Ne.symm hyx')
        obtain ⟨d'⟩ := ih d (by omega) hg t' hy'
        obtain ⟨d''⟩ := d'.bangL_swap (Ξ := (y, A) :: Ξ) (P' := P) (x := x') (by pc [h])
          (nodup_add1 w hy)
        rw [swap_self] at d''
        exact ⟨d''⟩
      · obtain ⟨u', hu', hu'n, hu'P, hu'u⟩ := fresh_bangL [y] (Γ := Γ) (Ξ := Ξ) (P := P)
          (P' := P.rename x' u) (u := u) (z := z) (C := C)
        have hu'y : u' ≠ y := hu' y (by simp)
        have hzu' : z ≠ u' := fun e => hu'n (e ▸ mem_names_chan)
        obtain ⟨d', s', hα, hb', hf'⟩ := bangL_rename h w hb d hxu hu'n hu'P hu'u
        have t₁ := (Trans.of_alpha hα.symm t').rename_pull (.inl hf') hb'
        rw [show (Label.inp z y).swap u' x' = .inp z y by
          simp [Label.swap, tr_of_ne hzu' hzx', tr_of_ne (Ne.symm hu'y) hyx']] at t₁
        have hy' : y ∉ (PJ.mk ((u', A') :: Γ) Δ (P.swap u u') z C).names :=
          not_mem_unr1 (not_mem_sub (P' := .nil) (C' := C) hy hΔΞ hyz) hu'y
        obtain ⟨d''⟩ := ih d' (by omega) hg t₁ hy'
        obtain ⟨d'''⟩ := d''.bangL_swap (Ξ := (y, A) :: Ξ) (P' := P) (x := x') (by pc [h])
          (nodup_add1 w hy)
        rw [swap_swap] at d'''
        exact ⟨d'''⟩
    | @bangR Γ Q x' y' A' w d => cases hg
    | @plusL Γ Ξ P Q z C x' A' B' Δ h w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
    | @withL₂ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; cases e
    | @withR Γ Ξ P Q x' A' B' w d₁ d₂ =>
      rcases t'.case_inv with ⟨e, -⟩ | ⟨e, -⟩ <;> cases e
    | @withL₁ Γ Ξ P z C x' A' B' Δ h w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; cases e
    | @plusR₁ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inl_inv; cases e
    | @plusR₂ Γ Ξ P x' A' B' w d =>
      obtain ⟨e, -⟩ := t'.inr_inv; cases e
    | @equiv Γ Δ P Q z C e d =>
      simp only [Typ.size] at hs
      obtain ⟨R', t₁, eR⟩ := Trans.of_scong e t'
      obtain ⟨d'⟩ := ih d (by omega) hg t₁ hy
      exact ⟨.equiv eR.symm d'⟩

/-! ## The lemmas at their usual form -/

theorem cli_inp {j : PJ} (t : Typ j) {x : Name} {D : Form} {Δ₀ : List Hyp} {y : Name} {R : Proc}
    (hp : j.lin.Perm ((x, D) :: Δ₀)) (t' : Trans j.proc (.inp x y) R) (hy : y ∉ j.names) :
    ∃ A B, D = A ⊗ B ∧ Nonempty (Typ ⟨j.unr, (y, A) :: (x, B) :: Δ₀, R, j.chan, j.goal⟩) :=
  cli_inp_aux _ t (Nat.le_refl _) hp t' hy

theorem cli_sel {j : PJ} (t : Typ j) {x : Name} {D : Form} {Δ₀ : List Hyp} {l : Bool} {R : Proc}
    (hp : j.lin.Perm ((x, D) :: Δ₀)) (t' : Trans j.proc (.sel x l) R) :
    ∃ A B, D = A & B ∧ Nonempty (Typ ⟨j.unr, (x, cond l A B) :: Δ₀, R, j.chan, j.goal⟩) :=
  cli_sel_aux _ t (Nat.le_refl _) hp t'

theorem cli_bra {j : PJ} (t : Typ j) {x : Name} {D : Form} {Δ₀ : List Hyp} {l : Bool} {R : Proc}
    (hp : j.lin.Perm ((x, D) :: Δ₀)) (t' : Trans j.proc (.bra x l) R) :
    ∃ A B, D = A ⊕ B ∧ Nonempty (Typ ⟨j.unr, (x, cond l A B) :: Δ₀, R, j.chan, j.goal⟩) :=
  cli_bra_aux _ t (Nat.le_refl _) hp t'

theorem prov_sel {j : PJ} (t : Typ j) {l : Bool} {R : Proc} {A B : Form} (hg : j.goal = A ⊕ B)
    (t' : Trans j.proc (.sel j.chan l) R) : Nonempty (Typ ⟨j.unr, j.lin, R, j.chan, cond l A B⟩) :=
  prov_sel_aux _ t (Nat.le_refl _) hg t'

theorem prov_bra {j : PJ} (t : Typ j) {l : Bool} {R : Proc} {A B : Form} (hg : j.goal = A & B)
    (t' : Trans j.proc (.bra j.chan l) R) : Nonempty (Typ ⟨j.unr, j.lin, R, j.chan, cond l A B⟩) :=
  prov_bra_aux _ t (Nat.le_refl _) hg t'

theorem copy_lemma {j : PJ} (t : Typ j) {u : Name} {A : Form} {y : Name} {R : Proc}
    (hu : (u, A) ∈ j.unr) (t' : Trans j.proc (.bout u y) R) (hy : y ∉ j.names) :
    Nonempty (Typ ⟨j.unr, (y, A) :: j.lin, R, j.chan, j.goal⟩) :=
  copy_aux _ t (Nat.le_refl _) hu t' hy

theorem prov_inp_lolli {j : PJ} (t : Typ j) {y : Name} {R : Proc} {A B : Form}
    (hg : j.goal = A ⊸ B) (t' : Trans j.proc (.inp j.chan y) R) (hy : y ∉ j.names) :
    Nonempty (Typ ⟨j.unr, (y, A) :: j.lin, R, j.chan, B⟩) :=
  prov_inp_lolli_aux _ t (Nat.le_refl _) hg t' hy

/-! ## The three continuation statements -/

/-- What a provider of `x : A ⊗ B` that sent `y` continues as: composed with
any client that received `y : A` and goes on with `x : B`, the two typed
under the cuts on `x` and `y` (CPT Lemma A.2, the provider half). -/
def ProvOut (Γ Δ : List Hyp) (x y : Name) (A B : Form) (R : Proc) : Prop :=
  ∀ (Δ' : List Hyp) (Q : Proc) (z : Name) (C : Form) (Ξ : List Hyp),
    Ξ.Perm (Δ ++ Δ') → (PJ.mk Γ Ξ Q z C).names.Nodup →
    x ∉ (PJ.mk Γ Ξ Q z C).names → y ∉ (PJ.mk Γ Ξ Q z C).names →
    Nonempty (Typ ⟨Γ, (y, A) :: (x, B) :: Δ', Q, z, C⟩) →
    Nonempty (Typ ⟨Γ, Ξ, .nu x (.nu y (.par R Q)), z, C⟩)

/-- What a provider of `x : !A` that received `y` continues as (CPT Lemma
A.8, the provider half): composed with a client that copied `y : A` and
keeps `x : !A`. -/
def ProvBang (Γ Δ : List Hyp) (x y : Name) (A : Form) (R : Proc) : Prop :=
  ∀ (Δ' : List Hyp) (Q : Proc) (z : Name) (C : Form) (Ξ : List Hyp),
    Ξ.Perm (Δ ++ Δ') → (PJ.mk Γ Ξ Q z C).names.Nodup →
    x ∉ (PJ.mk Γ Ξ Q z C).names → y ∉ (PJ.mk Γ Ξ Q z C).names →
    Nonempty (Typ ⟨Γ, (y, A) :: (x, !A) :: Δ', Q, z, C⟩) →
    Nonempty (Typ ⟨Γ, Ξ, .nu x (.nu y (.par R Q)), z, C⟩)

/-- What a client of `x : A ⊸ B` that sent `y` continues as (CPT Lemma A.4,
the client half): composed with any provider of `x : B` that received
`y : A`. -/
def CliLolli (Γ Δ₀ : List Hyp) (x y : Name) (A B : Form) (z : Name) (C : Form) (R : Proc) :
    Prop :=
  ∀ (Δ₁ : List Hyp) (P : Proc) (Ξ : List Hyp),
    Ξ.Perm (Δ₁ ++ Δ₀) → (PJ.mk Γ Ξ P z C).names.Nodup →
    x ∉ (PJ.mk Γ Ξ P z C).names → y ∉ (PJ.mk Γ Ξ P z C).names →
    Nonempty (Typ ⟨Γ, (y, A) :: Δ₁, P, x, B⟩) →
    Nonempty (Typ ⟨Γ, Ξ, .nu x (.nu y (.par P R)), z, C⟩)

/-- The provider half of the `⊗` case. -/
def ProvBoutStmt : Prop :=
  ∀ {j : PJ} (_ : Typ j) {y : Name} {R : Proc} {A B : Form}, j.goal = A ⊗ B →
    Trans j.proc (.bout j.chan y) R → y ∉ j.names → ProvOut j.unr j.lin j.chan y A B R

/-- The provider half of the `!` case. -/
def ProvBangStmt : Prop :=
  ∀ {j : PJ} (_ : Typ j) {y : Name} {R : Proc} {A : Form}, j.goal = !A →
    Trans j.proc (.inp j.chan y) R → y ∉ j.names → ProvBang j.unr j.lin j.chan y A R

/-- The client half of the `⊸` and `!` cases. -/
def CliBoutStmt : Prop :=
  ∀ {j : PJ} (_ : Typ j) {x : Name} {D : Form} {Δ₀ : List Hyp} {y : Name} {R : Proc},
    j.lin.Perm ((x, D) :: Δ₀) → Trans j.proc (.bout x y) R → y ∉ j.names →
    (∃ A B, D = A ⊸ B ∧ CliLolli j.unr Δ₀ x y A B j.chan j.goal R) ∨
    (∃ A : Form, D = !A ∧ Nonempty (Typ ⟨j.unr, (y, A) :: (x, !A) :: Δ₀, R, j.chan, j.goal⟩))


end PiDILL

#axioms_within_file [propext, Quot.sound]
