/-
G1c: every derivable DILL sequent of session types is typable.

The route of `campaign/statements.md`: DILL's cut elimination (S8), its
identity expansion (S11: init at atoms only) and its subformula property
(S12) give a derivation with no cut, whose instances of init are at
atoms, and all of whose formulas are subformulas of the session types of
the conclusion; a session type has no atom, `⊤` or `0` as a subformula,
so the derivation has no init, ⊤R or 0L, and the extraction G1b types
it.  Theory file: it ends with its bound on axioms.
-/
import PiDILL.Identity
import DILL.Cut
import DILL.Results

namespace PiDILL

open DILL

/-- A subformula of a session type is a session type. -/
theorem isSession_sub {C D : Form} (h : C.IsSub D) (hD : isSession D = true) :
    isSession C = true := by
  induction h with
  | refl => exact hD
  | tensor₁ _ ih | lolli₁ _ ih | wth₁ _ ih | plus₁ _ ih =>
    simp only [isSession, Bool.and_eq_true] at hD
    exact ih hD.1
  | tensor₂ _ ih | lolli₂ _ ih | wth₂ _ ih | plus₂ _ ih =>
    simp only [isSession, Bool.and_eq_true] at hD
    exact ih hD.2
  | bang _ ih =>
    simp only [isSession] at hD
    exact ih hD

/-- A formula of a sequent all of whose formulas are subformulas of
session types is itself a session type. -/
theorem session_of_in {j₀ : Seq} (hs : ∀ D ∈ j₀.forms, isSession D = true) {C : Form}
    (h : ∃ D ∈ j₀.forms, C.IsSub D) : isSession C = true := by
  obtain ⟨D, hD, hsub⟩ := h
  exact isSession_sub hsub (hs D hD)

/-- **The derivations G1c needs are in the image of Fig. 2.**  A
derivation with no cut, whose instances of init are at atoms, and every
formula of which is a subformula of a session type of `j₀`, uses no
init, ⊤R or 0L. -/
theorem inPi_lift {j₀ : Seq} (hs : ∀ D ∈ j₀.forms, isSession D = true) :
    ∀ {j : Seq} (d : CF j), d.Atomic →
      d.All (fun j' => ∀ C ∈ j'.forms, ∃ D ∈ j₀.forms, C.IsSub D) →
      (d.lift (c := true)).inPi = true := by
  intro j d
  induction d with
  | init A _ =>
    intro hA hS
    obtain ⟨a, rfl⟩ := hA
    have := session_of_in hs (hS.1 _ (List.mem_cons_self ..))
    simp [isSession] at this
  | topR =>
    intro _ hS
    have := session_of_in hs (hS.1 _ (List.mem_cons_self ..))
    simp [isSession] at this
  | zeroL Δ h =>
    intro _ hS
    have hm : 𝟎 ∈ _ := h.symm.mem_iff.1 (List.mem_cons_self ..)
    have := session_of_in hs (hS.1 _ (List.mem_cons_of_mem _ (List.mem_append_right _ hm)))
    simp [isSession] at this
  | cut hc => cases hc
  | cutU hc => cases hc
  | oneR => intro _ _; rfl
  | copy _ _ _ ih | tensorL _ _ _ _ _ ih | oneL _ _ _ ih | lolliR _ ih
  | withL₁ _ _ _ _ _ ih | withL₂ _ _ _ _ _ ih | plusR₁ _ ih | plusR₂ _ ih
  | bangL _ _ _ _ ih | bangR _ _ ih =>
    intro hA hS
    exact ih hA hS.2
  | tensorR _ _ _ _ _ ih₁ ih₂ | lolliL _ _ _ _ _ _ _ ih₁ ih₂ | withR _ _ ih₁ ih₂
  | plusL _ _ _ _ _ _ ih₁ ih₂ =>
    intro hA hS
    simp only [Fam.lift, Fam.inPi, Bool.and_eq_true]
    exact ⟨ih₁ hA.1 hS.2.1, ih₂ hA.2 hS.2.2⟩

/-- **G1c, PROVED.** -/
theorem completeness : Completeness := by
  intro Γ Δ z C hn hs hd
  obtain ⟨d⟩ := hd
  let e := identityExpansion _ (cutElimination _ d)
  have hin : (e.1.lift (c := true)).inPi = true :=
    inPi_lift (j₀ := tys Γ ⨾ tys Δ ⟹ C) hs e.1 e.2 (subformulaProperty _ e.1)
  obtain ⟨P, t, _⟩ := extraction Γ Δ z C hn e.1.lift hin
  exact ⟨P, ⟨t⟩⟩

end PiDILL

#axioms_within_file [propext, Quot.sound]
