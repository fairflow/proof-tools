/-
The lemmas of G4, progress (CPT Lemma 4.3, Lemmas A.11 and A.12): a typed
process with a guard at its top level, or providing a type other than `1`,
has a `τ`-transition, or a visible action on a name other than the one it
provides, or offers on that name the action its type promises
(`pg_claim`).  Proved by strong induction on the size of a typing; at a
cut whose two sides meet on the cut name, the types of the two sides fix
complementary actions, which synchronise.  Towards G4 (`Progress`), brief
2-3.  Theory file: it ends with its bound on axioms.
-/
import PiDILL.Principal
import PiDILL.ProgressTau

namespace PiDILL

open DILL Proc

/-! ## A guard at the top level -/

/-- A non-replicated guarded process at the top level, under `ν` and `∣`. -/
def pg_guard : Proc → Bool
  | .nil => false
  | .par P Q => pg_guard P || pg_guard Q
  | .nu _ P => pg_guard P
  | .out .. => true
  | .inp .. => true
  | .rep .. => false
  | .inl .. => true
  | .inr .. => true
  | .case .. => true

theorem pg_guard_swap (a b : Name) (P : Proc) : pg_guard (P.swap a b) = pg_guard P := by
  induction P <;> simp_all [Proc.swap, pg_guard]

theorem pg_guard_alpha {P Q : Proc} (h : Alpha P Q) : pg_guard P = pg_guard Q := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | nu_rn y y' P h => simp only [pg_guard, pg_guard_swap]
  | inp_rn => rfl
  | rep_rn => rfl
  | par _ _ ih₁ ih₂ => simp only [pg_guard, ih₁, ih₂]
  | nu y _ ih => simp only [pg_guard, ih]
  | out => rfl
  | inp => rfl
  | rep => rfl
  | inl => rfl
  | inr => rfl
  | case => rfl

theorem pg_guard_scong {P Q : Proc} (h : P ≡ₛ Q) : pg_guard P = pg_guard Q := by
  induction h with
  | par_nil P => simp only [pg_guard, Bool.or_false]
  | par_comm P Q => simp only [pg_guard]; cases pg_guard P <;> cases pg_guard Q <;> rfl
  | par_assoc P Q R =>
    simp only [pg_guard]; cases pg_guard P <;> cases pg_guard Q <;> cases pg_guard R <;> rfl
  | nu_nil x => rfl
  | nu_par x P Q h => rfl
  | nu_nu x y P => rfl
  | alpha h => exact pg_guard_alpha h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | par _ _ ih₁ ih₂ => simp only [pg_guard, ih₁, ih₂]
  | nu y _ ih => simp only [pg_guard, ih]
  | out => rfl
  | inp => rfl
  | rep => rfl
  | inl => rfl
  | inr => rfl
  | case => rfl

theorem pg_guard_nus (ns : List Name) (P : Proc) : pg_guard (nus ns P) = pg_guard P := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [nus, pg_guard, ih]

/-- A live process has a guard at its top level. -/
theorem pg_live_guard {P : Proc} (h : Live P) : pg_guard P = true := by
  obtain ⟨ns, G, R, hG, e⟩ := h
  rw [pg_guard_scong e, pg_guard_nus]
  cases G <;> simp_all [Proc.isGuard, pg_guard]

/-! ## A linear hypothesis of a type other than `1` and `!A` is used by a guard -/

/-- A type that a linear hypothesis must be used at by a guard. -/
def pg_nt : Form → Bool
  | .one => false
  | .bang _ => false
  | _ => true

theorem pg_guard_lin {j : PJ} (t : Typ j) :
    ∀ p ∈ j.lin, pg_nt p.2 = true → pg_guard j.proc = true := by
  induction t with
  | oneL x Δ h w d ih =>
    intro p hp hn
    rcases List.mem_cons.1 (h.subset hp) with e | hp'
    · subst e; simp [pg_nt] at hn
    · exact ih p hp' hn
  | oneR w => intro p hp; simp at hp
  | tensorL => intros; rfl
  | tensorR => intros; rfl
  | lolliL => intros; rfl
  | lolliR => intros; rfl
  | cut x A Δ Δ' h w fr d₁ d₂ ih₁ ih₂ =>
    intro p hp hn
    rcases List.mem_append.1 (h.subset hp) with hp' | hp'
    · simp only [pg_guard, ih₁ p hp' hn, Bool.true_or]
    · simp only [pg_guard, ih₂ p (List.mem_cons_of_mem _ hp') hn, Bool.or_true]
  | cutU u y A w fr d₁ d₂ ih₁ ih₂ =>
    intro p hp hn; simp only [pg_guard, ih₂ p hp hn, Bool.or_true]
  | copy => intros; rfl
  | @bangL Γ Ξ P P' z C x u A Δ h hb hr w d ih =>
    intro p hp hn
    subst hr
    rcases List.mem_cons.1 (h.subset hp) with e | hp'
    · subst e; simp [pg_nt] at hn
    · have g := ih p hp' hn
      by_cases hxu : x = u
      · subst hxu; show pg_guard (P.rename x x) = true; rw [rename_same]; exact g
      · show pg_guard (P.rename x u) = true
        rw [pg_guard_alpha (rename_alpha_swap ((bangL_hf h w d).resolve_right hxu) hb),
          pg_guard_swap]
        exact g
  | bangR w d ih => intro p hp; simp at hp
  | plusL => intros; rfl
  | withL₂ => intros; rfl
  | withR => intros; rfl
  | withL₁ => intros; rfl
  | plusR₁ => intros; rfl
  | plusR₂ => intros; rfl
  | equiv e d ih => intro p hp hn; rw [← pg_guard_scong e]; exact ih p hp hn

/-! ## Actions -/

/-- The names of a label other than its subject. -/
def pg_obj : Label → List Name
  | .tau => []
  | .out _ b => [b]
  | .bout _ b => [b]
  | .inp _ b => [b]
  | .sel _ _ => []
  | .bra _ _ => []

theorem pg_names_sub {α : Label} {n : Name} (h : n ∈ α.names) :
    α.subj = some n ∨ n ∈ pg_obj α := by
  cases α <;> simp only [Label.names, Label.subj, pg_obj, List.mem_cons, List.not_mem_nil,
    or_false] at h ⊢
  all_goals first
    | (rcases h with h | h <;> subst h <;> simp)
    | (subst h; simp)

theorem pg_bn_sub {α : Label} {n : Name} (h : n ∈ α.bn) : n ∈ pg_obj α := by
  cases α <;> simp_all [Label.bn, pg_obj]

theorem pg_obj_swap (α : Label) (a b : Name) : pg_obj (α.swap a b) = (pg_obj α).map (tr a b) := by
  cases α <;> rfl

theorem pg_subj_swap (α : Label) (a b : Name) : (α.swap a b).subj = (α.subj).map (tr a b) := by
  cases α <;> rfl

/-- `P` has an action `α`. -/
def pg_act (P : Proc) (α : Label) : Prop := ∃ Q, Trans P α Q

/-- A visible action of `P` not on `z`, its other names outside `L`. -/
def pg_vis (P : Proc) (z : Name) (L : List Name) : Prop :=
  ∃ α Q, Trans P α Q ∧ α ≠ .tau ∧ α.subj ≠ some z ∧ ∀ n ∈ pg_obj α, n ∉ L

/-- What a provider of `z : C` offers on `z`, the sent or received name
outside `L`; at `!A`, with no guard at the top level. -/
def pg_prov (P : Proc) (z : Name) (L : List Name) : Form → Prop
  | .tensor _ _ => ∃ y, y ∉ L ∧ pg_act P (.bout z y)
  | .lolli _ _ => ∃ y, y ∉ L ∧ pg_act P (.inp z y)
  | .bang _ => (∃ y, y ∉ L ∧ pg_act P (.inp z y)) ∧ pg_guard P = false
  | .wth _ _ => ∀ l, pg_act P (.bra z l)
  | .plus _ _ => ∃ l, pg_act P (.sel z l)
  | _ => False

/-- The conclusion of the progress lemma. -/
def pg_ok (P : Proc) (z : Name) (C : Form) (L : List Name) : Prop :=
  (∃ Q, Trans P .tau Q) ∨ pg_vis P z L ∨ pg_prov P z L C

theorem pg_prov_map {P P' : Proc} {z : Name} {L L' : List Name} {C : Form}
    (f : ∀ α, α.subj = some z → (∀ n ∈ pg_obj α, n ∉ L') → pg_act P' α → pg_act P α)
    (hL : ∀ n ∈ L, n ∈ L') (g : ∀ D, C = .bang D → pg_guard P' = false → pg_guard P = false)
    (k : pg_prov P' z L' C) : pg_prov P z L C := by
  cases C with
  | tensor A B =>
    obtain ⟨y, hy, a⟩ := k
    exact ⟨y, fun h => hy (hL y h), f _ rfl (by simp [pg_obj]; exact hy) a⟩
  | lolli A B =>
    obtain ⟨y, hy, a⟩ := k
    exact ⟨y, fun h => hy (hL y h), f _ rfl (by simp [pg_obj]; exact hy) a⟩
  | bang A =>
    obtain ⟨⟨y, hy, a⟩, hg⟩ := k
    exact ⟨⟨y, fun h => hy (hL y h), f _ rfl (by simp [pg_obj]; exact hy) a⟩, g A rfl hg⟩
  | wth A B => exact fun l => f _ rfl (by simp [pg_obj]) (k l)
  | plus A B =>
    obtain ⟨l, a⟩ := k
    exact ⟨l, f _ rfl (by simp [pg_obj]) a⟩
  | one => exact k.elim
  | atom _ => exact k.elim
  | top => exact k.elim
  | zero => exact k.elim

theorem pg_ok_scong {P P' : Proc} {z : Name} {C : Form} {L : List Name} (e : P ≡ₛ P')
    (k : pg_ok P' z C L) : pg_ok P z C L := by
  rcases k with ⟨Q, t⟩ | ⟨α, Q, t, h1, h2, h3⟩ | hp
  · obtain ⟨R, t', -⟩ := Trans.of_scong e t; exact .inl ⟨_, t'⟩
  · obtain ⟨R, t', -⟩ := Trans.of_scong e t; exact .inr (.inl ⟨α, _, t', h1, h2, h3⟩)
  · refine .inr (.inr (pg_prov_map (fun α _ _ ⟨Q, t⟩ => ?_) (fun _ h => h)
      (fun _ _ h => (pg_guard_scong e).trans h) hp))
    obtain ⟨R, t', -⟩ := Trans.of_scong e t; exact ⟨_, t'⟩

theorem pg_ok_mono {P : Proc} {z : Name} {C : Form} {L L' : List Name} (hL : ∀ n ∈ L, n ∈ L')
    (k : pg_ok P z C L') : pg_ok P z C L := by
  rcases k with h | ⟨α, Q, t, h1, h2, h3⟩ | hp
  · exact .inl h
  · exact .inr (.inl ⟨α, Q, t, h1, h2, fun n hn hm => h3 n hn (hL n hm)⟩)
  · exact .inr (.inr (pg_prov_map (fun _ _ _ a => a) hL (fun _ _ h => h) hp))

theorem pg_ok_swap {P : Proc} {z : Name} {C : Form} {L : List Name} {a b : Name} (ha : a ∈ L)
    (hb : b ∈ L) (hza : z ≠ a) (hzb : z ≠ b) (k : pg_ok P z C L) : pg_ok (P.swap a b) z C L := by
  have hfix : ∀ n, n ∉ L → tr a b n = n := fun n hn =>
    pg_tr_ne (fun e => hn (e ▸ ha)) (fun e => hn (e ▸ hb))
  have hz : tr a b z = z := pg_tr_ne hza hzb
  rcases k with ⟨Q, t⟩ | ⟨α, Q, t, h1, h2, h3⟩ | hp
  · exact .inl ⟨_, t.swap a b⟩
  · refine .inr (.inl ⟨α.swap a b, _, t.swap a b, ?_, ?_, ?_⟩)
    · cases α <;> simp_all [Label.swap]
    · rw [pg_subj_swap]
      intro e
      cases hs : α.subj with
      | none => rw [hs] at e; cases e
      | some s =>
        rw [hs] at e
        simp only [Option.map_some, Option.some.injEq] at e
        have : s = z := by rw [← tr_tr a b s, e, hz]
        exact h2 (hs.trans (congrArg some this))
    · intro n hn
      rw [pg_obj_swap, List.mem_map] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      rw [hfix m (h3 m hm)]; exact h3 m hm
  · refine .inr (.inr (pg_prov_map (fun α hs ho ⟨Q, t⟩ => ?_) (fun _ h => h)
      (fun _ _ h => (pg_guard_swap a b P).trans h) hp))
    have e : α.swap a b = α := by
      apply Label.swap_of_not_mem
      · intro hm
        rcases pg_names_sub hm with e | e
        · rw [hs] at e; cases e; exact hza rfl
        · exact ho a e ha
      · intro hm
        rcases pg_names_sub hm with e | e
        · rw [hs] at e; cases e; exact hzb rfl
        · exact ho b e hb
    have t' := t.swap a b
    rw [e] at t'
    exact ⟨_, t'⟩

/-! ## Actions of prefixes -/

theorem pg_inp_any (x z : Name) (S : Proc) (L : List Name) :
    ∃ b, b ∉ L ∧ pg_act (.inp x z S) (.inp x b) := by
  obtain ⟨b, hb⟩ := pg_fresh L
  obtain ⟨S₀, hα, hb₀⟩ := alpha_avoid [b] S
  exact ⟨b, hb, _, (TransR.inp x z b (.alpha hα) (hb₀ b (by simp))).toTrans⟩

theorem pg_rep_inp (x z : Name) (S : Proc) (b : Name) : pg_act (.rep x z S) (.inp x b) := by
  obtain ⟨S₀, hα, hb₀⟩ := alpha_avoid [b] S
  exact ⟨_, (TransR.rep x z b (.alpha hα) (hb₀ b (by simp))).toTrans⟩

theorem pg_bout_any (x y : Name) (S : Proc) (hxy : x ≠ y) (L : List Name) :
    ∃ b, b ∉ L ∧ pg_act (.nu y (.out x y S)) (.bout x b) := by
  obtain ⟨b, hb⟩ := pg_fresh (L ++ [x, y] ++ (Proc.nu y (.out x y S)).fn)
  have hbL : b ∉ L := fun h => hb (by simp [h])
  have hbx : b ≠ x := fun h => hb (by simp [h])
  have hbfn : b ∉ (Proc.nu y (.out x y S)).fn := fun h => hb (by simp [h])
  have hα := Alpha.nu_rn y b (.out x y S) hbfn
  simp only [Proc.swap, tr_left, pg_tr_ne hxy (Ne.symm hbx)] at hα
  exact ⟨b, hbL, _, Trans.of_alpha hα (TransR.opn b (TransR.out x b _) (Ne.symm hbx)).toTrans⟩

theorem pg_braR_any : ∀ {Q : Proc} {α : Label} {Q' : Proc}, TransR Q α Q' → ∀ {a : Name} {l : Bool},
    α = .bra a l → ∀ l', ∃ Q'', TransR Q (.bra a l') Q'' := by
  intro Q α Q' t
  induction t with
  | caseL x P R => intro a l hα l'; cases hα; cases l' <;> exact ⟨_, by constructor⟩
  | caseR x P R => intro a l hα l'; cases hα; cases l' <;> exact ⟨_, by constructor⟩
  | res y t h ih =>
    intro a l hα l'; subst hα
    obtain ⟨Q'', t''⟩ := ih rfl l'
    exact ⟨_, .res y t'' (by simpa [Label.names] using h)⟩
  | parL Q t h ih =>
    intro a l hα l'; subst hα
    obtain ⟨Q'', t''⟩ := ih rfl l'
    exact ⟨_, .parL Q t'' (by simp [Label.bn])⟩
  | parR P t h ih =>
    intro a l hα l'; subst hα
    obtain ⟨Q'', t''⟩ := ih rfl l'
    exact ⟨_, .parR P t'' (by simp [Label.bn])⟩
  | out => intro a l hα; cases hα
  | inp => intro a l hα; cases hα
  | rep => intro a l hα; cases hα
  | inl => intro a l hα; cases hα
  | inr => intro a l hα; cases hα
  | opn => intro a l hα; cases hα
  | com => intro a l hα; cases hα
  | closeL => intro a l hα; cases hα
  | closeR => intro a l hα; cases hα

theorem pg_bra_any {Q Q' : Proc} {a : Name} {l : Bool} (t : Trans Q (.bra a l) Q') (l' : Bool) :
    pg_act Q (.bra a l') := by
  obtain ⟨Q₀, h₀, t₀⟩ := t
  obtain ⟨Q'', t''⟩ := pg_braR_any t₀ rfl l'
  exact ⟨_, Q₀, h₀, t''⟩

/-! ## Lifting an action through a cut -/

theorem pg_liftR {v : Name} {A B B' : Proc} {α : Label} {L : List Name} (t : Trans B α B')
    (hs : α.subj ≠ some v) (ho : ∀ n ∈ pg_obj α, n ∉ L) (hL : ∀ n ∈ v :: A.fn, n ∈ L) :
    Trans (.nu v (.par A B)) α (.nu v (.par A B')) :=
  Trans.res v (Trans.parR A t (fun n hn hm => ho n (pg_bn_sub hn) (hL n (by simp [hm]))))
    (fun hm => by
      rcases pg_names_sub hm with e | e
      · exact hs e
      · exact ho v e (hL v (by simp)))

theorem pg_liftL {v : Name} {A A' B : Proc} {α : Label} {L : List Name} (t : Trans A α A')
    (hs : α.subj ≠ some v) (ho : ∀ n ∈ pg_obj α, n ∉ L) (hL : ∀ n ∈ v :: B.fn, n ∈ L) :
    Trans (.nu v (.par A B)) α (.nu v (.par A' B)) :=
  Trans.res v (Trans.parL B t (fun n hn hm => ho n (pg_bn_sub hn) (hL n (by simp [hm]))))
    (fun hm => by
      rcases pg_names_sub hm with e | e
      · exact hs e
      · exact ho v e (hL v (by simp)))

theorem pg_prov_liftR {v z : Name} {A B : Proc} {C : Form} {L L₂ : List Name} (hvz : v ≠ z)
    (hA : ∀ D, C = .bang D → pg_guard A = false) (hL : ∀ n ∈ v :: (A.fn ++ L), n ∈ L₂)
    (k : pg_prov B z L₂ C) : pg_prov (.nu v (.par A B)) z L C := by
  have hL' : ∀ n ∈ v :: A.fn, n ∈ L₂ := fun n hn => hL n (by
    rcases List.mem_cons.1 hn with e | hn
    · exact e ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hn))
  have hsv : some z ≠ some v := fun e => hvz (Option.some.inj e).symm
  have f : ∀ α, α.subj = some z → (∀ n ∈ pg_obj α, n ∉ L₂) → pg_act B α →
      pg_act (.nu v (.par A B)) α := fun α hs ho ⟨Q, t⟩ =>
    ⟨_, pg_liftR t (by rw [hs]; exact hsv) ho hL'⟩
  have hLL : ∀ n ∈ L, n ∈ L₂ := fun n hn => hL n (List.mem_cons_of_mem _ (List.mem_append_right _ hn))
  exact pg_prov_map f hLL (fun D e h => by simp only [pg_guard, hA D e, h, Bool.or_false]) k

end PiDILL

#axioms_within_file [propext, Quot.sound]
