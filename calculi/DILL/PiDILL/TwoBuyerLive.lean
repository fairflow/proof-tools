/-
G9's deadlock freedom applied to the protocol's own states, and the
runs' ends by reduction (`TwoBuyerRunLive`, `TwoBuyerEndStuck`, stated in
`TwoBuyer.lean` before these proofs).  Theory file: it ends with its
bound on axioms.
-/
import PiDILL.TwoBuyerProofs
import PiDILL.Harmony
import PiDILL.CongNFBasic

namespace PiDILL.TwoBuyer

open DILL Proc

/-- A computable sufficient test of liveness: the standard form has a
non-replicated guarded thread. -/
def tb_liveB (Q : Proc) : Bool :=
  match sf Q with
  | some (_, ts) => ts.any Proc.isGuard
  | none => false

theorem tb_live_of_liveB {Q : Proc} (h : tb_liveB Q = true) : Live Q := by
  unfold tb_liveB at h
  match hs : sf Q with
  | none => rw [hs] at h; cases h
  | some (ns, ts) =>
    rw [hs] at h
    obtain ⟨G, hG, hg⟩ := List.any_eq_true.1 h
    obtain ⟨r, _, hp⟩ := CD.cd_picks_complete hG
    exact ⟨ns, G, parL r, hg, (sf_sound hs).trans (nus_cong ns (parL_perm hp))⟩

theorem tb_runLiveB (half : Bool) :
    ((run 20 (system half)).dropLast.all tb_liveB) = true := by
  cases half <;> decide +kernel

/-- **PROVED**: every process of each run but the last is live. -/
theorem tb_runLive : TwoBuyerRunLive := fun half Q hQ =>
  tb_live_of_liveB (List.all_eq_true.1 (tb_runLiveB half) Q hQ)

/-- A process `≡ 0` has no reduction. -/
theorem tb_no_red_of_nil {P : Proc} (e : P ≡ₛ .nil) : ¬ ∃ R, P ⟶ R := by
  rintro ⟨R, r⟩
  obtain ⟨Q', t, _⟩ := red_trans r
  obtain ⟨_, t', _⟩ := Trans.of_scong e.symm t
  exact Trans.nil_inv t'

/-- **PROVED**: the last process of each run has no reduction at all. -/
theorem tb_endStuck : TwoBuyerEndStuck := fun half => by
  obtain ⟨P, hP, e⟩ := tb_endsInNil half
  exact ⟨P, hP, tb_no_red_of_nil e⟩

theorem tb_reds_of_steps : ∀ {l : List Proc}, Steps l → ∀ {P : Proc}, l.head? = some P →
    ∀ Q ∈ l, tb_Reds P Q
  | _, .one P', P, hP, Q, hQ => by
    simp only [List.head?, Option.some.injEq] at hP
    simp only [List.mem_singleton] at hQ
    subst hP; subst hQ; exact .refl _
  | _, .cons (Q := Q₁) hr s, P, hP, Q, hQ => by
    simp only [List.head?, Option.some.injEq] at hP
    subst hP
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact .refl _
    · exact .step hr (tb_reds_of_steps s rfl Q hQ)

/-- Every process of a run is reached from its first by reductions. -/
theorem tb_reds_of_mem_run (half : Bool) :
    ∀ Q ∈ run 20 (system half), tb_Reds (system half) Q := by
  obtain ⟨l, hl⟩ := run_head 20 (system half)
  exact tb_reds_of_steps (run_steps 20 (system half)) (by rw [hl]; rfl)

/-- Deadlock freedom applied: every process of each run but the last
reduces, by `tb_deadlockFree` (G4), not by the step function. -/
theorem tb_runReduces (half : Bool) :
    ∀ Q ∈ (run 20 (system half)).dropLast, ∃ R, Q ⟶ R := fun Q hQ =>
  tb_deadlockFree half Q (tb_reds_of_mem_run half Q (List.dropLast_subset _ hQ)) (tb_runLive half Q hQ)

end PiDILL.TwoBuyer

#axioms_within_file [propext, Quot.sound]
