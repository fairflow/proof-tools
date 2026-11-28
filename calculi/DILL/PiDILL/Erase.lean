/-
Erasure: a typing of πDILL is a derivation of DILL.  The names and the
process are dropped, each rule of CPT Fig. 2 becomes the rule of DILL it
was made from (CPT p. 13: "obtained by erasing the sequent calculus proof
terms"), and the closure under `≡` leaves no trace.  Theory file: it ends
with its bound on axioms.
-/
import PiDILL.Typing

namespace PiDILL

open DILL

/-- The types of a context. -/
abbrev tys (Γ : List Hyp) : List Form := Γ.map (·.2)

/-- The DILL sequent of a judgment: `Γ; Δ ⊢ P :: z:C` without its names
and its process. -/
def PJ.seq (j : PJ) : Seq := tys j.unr ⨾ tys j.lin ⟹ j.goal

/-- **Erasure**: a typing of `j` gives a DILL derivation, with the cuts,
of `j.seq`.  Structural recursion on the typing. -/
def Typ.erase : {j : PJ} → Typ j → Fam true j.seq
  | _, .oneL _ Δ h _ d => .oneL (tys Δ) (by simpa using h.map (·.2)) d.erase
  | _, .oneR _ => .oneR (List.Perm.refl _)
  | _, .tensorL _ _ A B Δ h _ d =>
      .tensorL A B (tys Δ) (by simpa using h.map (·.2)) d.erase
  | _, .tensorR Δ Δ' h _ _ d₁ d₂ =>
      .tensorR (tys Δ) (tys Δ') (by simpa using h.map (·.2)) d₁.erase d₂.erase
  | _, .lolliL _ _ A B Δ Δ' h _ _ d₁ d₂ =>
      .lolliL A B (tys Δ) (tys Δ') (by simpa using h.map (·.2)) d₁.erase d₂.erase
  | _, .lolliR _ d => .lolliR d.erase
  | _, .cut _ A Δ Δ' h _ _ d₁ d₂ =>
      .cut rfl A (tys Δ) (tys Δ') (by simpa using h.map (·.2)) d₁.erase d₂.erase
  | _, .cutU _ _ A _ _ d₁ d₂ => .cutU rfl A d₁.erase d₂.erase
  | _, .copy _ _ A hΓ _ _ d => .copy A (List.mem_map_of_mem hΓ) d.erase
  | _, .bangL _ _ A Δ h _ _ _ d => .bangL A (tys Δ) (by simpa using h.map (·.2)) d.erase
  | _, .bangR _ d => .bangR (List.Perm.refl _) d.erase
  | _, .plusL _ A B Δ h _ d₁ d₂ =>
      .plusL A B (tys Δ) (by simpa using h.map (·.2)) d₁.erase d₂.erase
  | _, .withL₂ _ A B Δ h _ d => .withL₂ A B (tys Δ) (by simpa using h.map (·.2)) d.erase
  | _, .withR _ d₁ d₂ => .withR d₁.erase d₂.erase
  | _, .withL₁ _ A B Δ h _ d => .withL₁ A B (tys Δ) (by simpa using h.map (·.2)) d.erase
  | _, .plusR₁ _ d => .plusR₁ d.erase
  | _, .plusR₂ _ d => .plusR₂ d.erase
  | _, .equiv _ d => d.erase

end PiDILL

#axioms_within_file [propext, Quot.sound]
