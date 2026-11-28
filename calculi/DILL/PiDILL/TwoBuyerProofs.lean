/-
The statements of `PiDILL/TwoBuyer.lean`, proved, and the one left OPEN
(brief 2-4, G9).  The typings are built with the explorer's tactic
`pimove` (`PiDILL/Tactic.lean`), each a `Der S j` read back as a typing
by `famOfDer` (`PiDILL/Move.lean`, S1); the system's typing is three
cuts, a term.  Fidelity and deadlock freedom are the campaign's G3
(`subjectReduction`, `PiDILL/Continuation.lean`) and G4 (`progress`,
`PiDILL/Progress.lean`) at the system; the runs are computed by the
kernel (`decide +kernel`); the `≡` facts are those `pidillcong` found and
the kernel checked (`PiDILL/TwoBuyerFacts.lean`).  Theory file: it ends with its bound on
axioms.
-/
import PiDILL.TwoBuyer
import PiDILL.Tactic
import PiDILL.TypedRun
import PiDILL.Progress
import PiDILL.TwoBuyerFacts

namespace PiDILL.TwoBuyer

open ProofTools ProofTools.Explore DILL Proc

/-! ## The parties' typings, a move at a time -/

/-- Seller's typing, a move at a time: the rules' process first, by `≡`;
then T⊸R (the title), T⊗R twice (the quotes), T&R (`ok`/`quit`). -/
def sellerD : Der S ([] ⨾ [] ⊢ Seller ∷ sl ⦂ SellerT) := by
  pimove equiv (tb_rules Seller) (tb_cert Seller)
  pimove lolliR 𝟏 (𝟏 ⊗ (𝟏 ⊗ SellerDecision))
  pimove oneL t2
  pimove tensorR 𝟏 (𝟏 ⊗ SellerDecision) []
  pimove oneR
  pimove tensorR 𝟏 SellerDecision []
  pimove oneR
  pimove withR (𝟏 ⊸ (𝟏 ⊗ 𝟏)) 𝟏
  pimove lolliR 𝟏 (𝟏 ⊗ 𝟏)
  pimove oneL a2
  pimove tensorR 𝟏 𝟏 []
  pimove oneR
  pimove oneR
  pimove oneR

/-- Buyer1's typing, with either share: T⊗R (the title), T⊸R (the
quote), T⊕R1 or T⊕R2 (the share). -/
def buyer1D : (half : Bool) → Der S ([] ⨾ [] ⊢ Buyer1 half ∷ b1 ⦂ Buyer1T)
  | true => by
    pimove equiv (tb_rules (Buyer1 true)) (tb_cert (Buyer1 true))
    pimove tensorR 𝟏 (𝟏 ⊸ (𝟏 ⊕ 𝟏)) []
    pimove oneR
    pimove lolliR 𝟏 (𝟏 ⊕ 𝟏)
    pimove plusR₁ 𝟏 𝟏
    pimove oneL q2
    pimove oneR
  | false => by
    pimove equiv (tb_rules (Buyer1 false)) (tb_cert (Buyer1 false))
    pimove tensorR 𝟏 (𝟏 ⊸ (𝟏 ⊕ 𝟏)) []
    pimove oneR
    pimove lolliR 𝟏 (𝟏 ⊕ 𝟏)
    pimove plusR₂ 𝟏 𝟏
    pimove oneL q2
    pimove oneR

/-- Buyer2's typing: T⊸R (the quote), T&R (the share offered); on "half"
T⊕R1 (`ok`), T⊗R (the address), T⊸R (the date); on "less" T⊕R2
(`quit`). -/
def buyer2D : Der S ([] ⨾ [] ⊢ Buyer2 ∷ b2 ⦂ Buyer2T) := by
  pimove equiv (tb_rules Buyer2) (tb_cert Buyer2)
  pimove lolliR 𝟏 (Answer & Answer)
  pimove oneL r2
  pimove withR Answer Answer
  pimove plusR₁ (𝟏 ⊗ (𝟏 ⊸ 𝟏)) 𝟏
  pimove tensorR 𝟏 (𝟏 ⊸ 𝟏) []
  pimove oneR
  pimove lolliR 𝟏 𝟏
  pimove oneL d2
  pimove oneR
  pimove plusR₂ (𝟏 ⊗ (𝟏 ⊸ 𝟏)) 𝟏
  pimove oneR

/-- The medium's typing: a left rule on the session of the party that
acts at each step (T⊗L to receive a name, T⊸L to send one, T⊕L to
receive a choice, T&L1 or T&L2 to make one), the received name of type
`1` given to the first premise of the next T⊸L, which forwards it (CP's
`[u↔v]` at type `1` is `0`).  The same moves after either share. -/
def mediumD : Der S MediumJ := by
  pimove equiv (tb_rules Medium) (tb_cert Medium)
  pimove tensorL b1 𝟏 (𝟏 ⊸ (𝟏 ⊕ 𝟏))
  pimove lolliL sl 𝟏 (𝟏 ⊗ (𝟏 ⊗ SellerDecision)) [(t1, 𝟏)]
  pimove oneL t1
  pimove oneR
  pimove tensorL sl 𝟏 (𝟏 ⊗ SellerDecision)
  pimove lolliL b1 𝟏 (𝟏 ⊕ 𝟏) [(q1, 𝟏)]
  pimove oneL q1
  pimove oneR
  pimove tensorL sl 𝟏 SellerDecision
  pimove lolliL b2 𝟏 (Answer & Answer) [(r1, 𝟏)]
  pimove oneL r1
  pimove oneR
  pimove plusL b1 𝟏 𝟏
  pimove withL₁ b2 Answer Answer
  pimove plusL b2 (𝟏 ⊗ (𝟏 ⊸ 𝟏)) 𝟏
  pimove withL₁ sl (𝟏 ⊸ (𝟏 ⊗ 𝟏)) 𝟏
  pimove tensorL b2 𝟏 (𝟏 ⊸ 𝟏)
  pimove lolliL sl 𝟏 (𝟏 ⊗ 𝟏) [(a1, 𝟏)]
  pimove oneL a1
  pimove oneR
  pimove tensorL sl 𝟏 𝟏
  pimove lolliL b2 𝟏 𝟏 [(d1, 𝟏)]
  pimove oneL d1
  pimove oneR
  pimove oneL b1
  pimove oneL b2
  pimove oneL sl
  pimove oneR
  pimove withL₂ sl (𝟏 ⊸ (𝟏 ⊗ 𝟏)) 𝟏
  pimove oneL b1
  pimove oneL b2
  pimove oneL sl
  pimove oneR
  pimove withL₂ b2 Answer Answer
  pimove plusL b2 (𝟏 ⊗ (𝟏 ⊸ 𝟏)) 𝟏
  pimove withL₁ sl (𝟏 ⊸ (𝟏 ⊗ 𝟏)) 𝟏
  pimove tensorL b2 𝟏 (𝟏 ⊸ 𝟏)
  pimove lolliL sl 𝟏 (𝟏 ⊗ 𝟏) [(a1, 𝟏)]
  pimove oneL a1
  pimove oneR
  pimove tensorL sl 𝟏 𝟏
  pimove lolliL b2 𝟏 𝟏 [(d1, 𝟏)]
  pimove oneL d1
  pimove oneR
  pimove oneL b1
  pimove oneL b2
  pimove oneL sl
  pimove oneR
  pimove withL₂ sl (𝟏 ⊸ (𝟏 ⊗ 𝟏)) 𝟏
  pimove oneL b1
  pimove oneL b2
  pimove oneL sl
  pimove oneR

/-- `·; · ⊢ Seller :: sl:SellerT`. -/
def sellerTyp : Typ ([] ⨾ [] ⊢ Seller ∷ sl ⦂ SellerT) := famOfDer sellerD

/-- `·; · ⊢ Buyer1 half :: b1:Buyer1T`. -/
def buyer1Typ (half : Bool) : Typ ([] ⨾ [] ⊢ Buyer1 half ∷ b1 ⦂ Buyer1T) := famOfDer (buyer1D half)

/-- `·; · ⊢ Buyer2 :: b2:Buyer2T`. -/
def buyer2Typ : Typ ([] ⨾ [] ⊢ Buyer2 ∷ b2 ⦂ Buyer2T) := famOfDer buyer2D

/-- `·; b1:Buyer1T, b2:Buyer2T, sl:SellerT ⊢ Medium :: z:1`. -/
def mediumTyp : Typ MediumJ := famOfDer mediumD

/-- **PROVED**: each party is typed. -/
theorem tb_partiesTyped : PartiesTyped :=
  ⟨⟨sellerTyp⟩, fun half => ⟨buyer1Typ half⟩, ⟨buyer2Typ⟩, ⟨mediumTyp⟩⟩

/-! ## The system -/

/-- `·; · ⊢ system half :: z:1`: Tcut on `sl` (Seller the provider), on
`b2` (Buyer2), on `b1` (Buyer1), the medium the client of all three. -/
def systemTyp (half : Bool) : Typ ([] ⨾ [] ⊢ system half ∷ z ⦂ 𝟏) :=
  -- the side conditions read the zones and `z` only; `decide` wants a
  -- closed judgment, so it is checked at each share
  match half with
  | true => cuts true
  | false => cuts false
where
  cuts (h : Bool) (w₁ : (PJ.mk [] [] (system h) z 𝟏).names.Nodup := by decide)
      (f₁ : sl ∉ (PJ.mk [] [] (system h) z 𝟏).names := by decide)
      (w₂ : (PJ.mk [] [(sl, SellerT)] (.nu b2 (Buyer2 ∣ .nu b1 (Buyer1 h ∣ Medium))) z 𝟏).names.Nodup
        := by decide)
      (f₂ : b2 ∉ (PJ.mk [] [(sl, SellerT)] (.nu b2 (Buyer2 ∣ .nu b1 (Buyer1 h ∣ Medium))) z 𝟏).names
        := by decide)
      (w₃ : (PJ.mk [] [(b2, Buyer2T), (sl, SellerT)] (.nu b1 (Buyer1 h ∣ Medium)) z 𝟏).names.Nodup
        := by decide)
      (f₃ : b1 ∉ (PJ.mk [] [(b2, Buyer2T), (sl, SellerT)] (.nu b1 (Buyer1 h ∣ Medium)) z 𝟏).names
        := by decide) :
      Typ ([] ⨾ [] ⊢ system h ∷ z ⦂ 𝟏) :=
    .cut sl SellerT [] [] (.refl _) w₁ f₁ sellerTyp
      (.cut b2 Buyer2T [] [(sl, SellerT)] (.refl _) w₂ f₂ buyer2Typ
        (.cut b1 Buyer1T [] [(b2, Buyer2T), (sl, SellerT)] (.refl _) w₃ f₃ (buyer1Typ h) mediumTyp))

/-- **PROVED**: the system is typed at `·; · ⊢ − :: z:1`, with either
share. -/
theorem tb_typed : TwoBuyerTyped := fun half => ⟨systemTyp half⟩

/-- G3 over any number of steps. -/
theorem tb_reds_typed {Γ Δ : List Hyp} {z' : Name} {C : Form} {P Q : Proc}
    (r : tb_Reds P Q) (t : Nonempty (Typ (Γ ⨾ Δ ⊢ P ∷ z' ⦂ C))) :
    Nonempty (Typ (Γ ⨾ Δ ⊢ Q ∷ z' ⦂ C)) := by
  induction r with
  | refl => exact t
  | step h _ ih => exact ih (subjectReduction _ _ _ _ _ _ t h)

/-- **PROVED**, session fidelity: every reduct of the system, in any
number of steps, is typed as the system is (G3). -/
theorem tb_fidelity : TwoBuyerFidelity := fun half _ r => tb_reds_typed r ⟨systemTyp half⟩

/-- **PROVED**, deadlock freedom: every live reduct of the system reduces
(G4, at the reduct's typing from `tb_fidelity`). -/
theorem tb_deadlockFree : TwoBuyerDeadlockFree :=
  fun half Q r hl => progress Q z (tb_fidelity half Q r) hl

/-- **PROVED**: every process of the system's run is typed (`typedRun`). -/
theorem tb_runTyped : TwoBuyerRunTyped := fun half => typedRun ⟨systemTyp half⟩ 20

/-! ## The runs, computed by the kernel -/

theorem tb_accept_length : (run 20 (system true)).length = 15 := by decide +kernel

theorem tb_accept_end_reducts : (tb_final true).map reducts = some [] := by decide +kernel

/-- The names the last process of the accept run restricts, in the order
they were made: the three channels, then each message's two hops. -/
theorem tb_accept_end_sf :
    (tb_final true).bind sf = some ([sl, b2, b1, t1, t2, q1, q2, r1, r2, a1, a2, d1, d2], []) := by
  decide +kernel

theorem tb_quit_length : (run 20 (system false)).length = 11 := by decide +kernel

theorem tb_quit_end_reducts : (tb_final false).map reducts = some [] := by decide +kernel

theorem tb_quit_end_sf :
    (tb_final false).bind sf = some ([sl, b2, b1, t1, t2, q1, q2, r1, r2], []) := by
  decide +kernel

/-- **PROVED**: the accept branch. -/
theorem tb_acceptRun : TwoBuyerAcceptRun := by
  refine ⟨tb_accept_length, ?_⟩
  have h1 := tb_accept_end_reducts
  have h2 := tb_accept_end_sf
  cases hP : tb_final true with
  | none => rw [hP] at h1; cases h1
  | some P =>
    rw [hP] at h1 h2
    simp only [Option.map_some, Option.some.injEq, Option.bind_some] at h1 h2
    exact ⟨P, _, rfl, h1, h2, by decide⟩

/-- **PROVED**: the quit branch. -/
theorem tb_quitRun : TwoBuyerQuitRun := by
  refine ⟨tb_quit_length, ?_⟩
  have h1 := tb_quit_end_reducts
  have h2 := tb_quit_end_sf
  cases hP : tb_final false with
  | none => rw [hP] at h1; cases h1
  | some P =>
    rw [hP] at h1 h2
    simp only [Option.map_some, Option.some.injEq, Option.bind_some] at h1 h2
    exact ⟨P, _, rfl, h1, h2, by decide⟩

/-- `(νn⃗)0 ≡ 0`. -/
theorem tb_nus_nil : ∀ ns : List Name, nus ns .nil ≡ₛ .nil
  | [] => .refl _
  | n :: ns => .trans (.nu n (tb_nus_nil ns)) (.nu_nil n)

/-- A process whose standard form has no thread is `≡ 0`. -/
theorem tb_sf_nil {P : Proc} {ns : List Name} (h : sf P = some (ns, [])) : P ≡ₛ .nil :=
  .trans (sf_sound h) (tb_nus_nil ns)

/-- **PROVED**: each run ends in inaction. -/
theorem tb_endsInNil : TwoBuyerEndsInNil := by
  intro half
  cases half
  · obtain ⟨_, P, _, hP, _, h, _⟩ := tb_quitRun
    exact ⟨P, hP, tb_sf_nil h⟩
  · obtain ⟨_, P, _, hP, _, h, _⟩ := tb_acceptRun
    exact ⟨P, hP, tb_sf_nil h⟩

/-! ## `≡`, from the facts found by `pidillcong` -/

/-- **PROVED**: the system is CP's flat system, up to `≡` (facts
`system_half_flat`, `system_less_flat`). -/
theorem tb_flat : TwoBuyerFlat
  | true => TwoBuyerFacts.fact_system_half_flat
  | false => TwoBuyerFacts.fact_system_less_flat

/-- **PROVED**: the two shares give systems that are not congruent (fact
`half_against_less`, a refutation certificate checked by the kernel). -/
theorem tb_sharesDiffer : TwoBuyerSharesDiffer := TwoBuyerFacts.refute_half_against_less

/-- The certificates of `tb_rules P ≡ P` that the typings use agree with
what the runner found for the same questions (facts `*_rules`). -/
theorem tb_rules_found :
    tb_rules Seller ≡ₛ Seller ∧ tb_rules (Buyer1 true) ≡ₛ Buyer1 true ∧
    tb_rules (Buyer1 false) ≡ₛ Buyer1 false ∧ tb_rules Buyer2 ≡ₛ Buyer2 ∧
    tb_rules Medium ≡ₛ Medium :=
  ⟨TwoBuyerFacts.fact_seller_rules, TwoBuyerFacts.fact_buyer1_half_rules,
    TwoBuyerFacts.fact_buyer1_less_rules, TwoBuyerFacts.fact_buyer2_rules,
    TwoBuyerFacts.fact_medium_rules⟩

/-- The last processes of the runs are `≡ 0` by the runner's certificates
too (facts `accept_end_nil`, `quit_end_nil`), besides `tb_endsInNil`. -/
theorem tb_ends_found :
    (tb_final true).getD .nil ≡ₛ .nil ∧ (tb_final false).getD .nil ≡ₛ .nil :=
  ⟨TwoBuyerFacts.fact_accept_end_nil, TwoBuyerFacts.fact_quit_end_nil⟩

/-! ## OPEN: the cyclic system is not typable

`TwoBuyerCyclicUntypable` is left OPEN.  The argument, in prose: the
three threads `SellerP`, `Buyer1P half`, `Buyer2P` each begin with a
prefix, so `≡` (CPT Def. 2.2) can move the restrictions on `s1`, `s2`,
`bb` and the parallel compositions around them, and rename bound names,
but cannot split or merge the threads.  In a typing, the only rules whose
process is a parallel composition not under a prefix are Tcut and Tcut!
(T⊗R and T⊸L put theirs under an output); no thread is replicated, so
the composition of the three threads is typed by Tcut alone, after
`equiv`: some cut `(νx)(P ∣ Q)` has the threads divided between `P` and
`Q`, with one thread on one side.  Its premises' linear zones are
disjoint parts of the conclusion's, and the only name the two sides may
share is the cut name `x`.  But each thread has a free name in common
with each of the other two (`s1`, `s2`, `bb`: the sessions form a
triangle), so a thread alone on one side shares two names with the other
side.  To make this a proof one needs an inversion lemma for `Typ` up to
`≡`: from a typing of a process `≡` to a composition of guarded threads,
a cut tree over the threads.  That lemma is not among the campaign's
results, and is not done here. -/

end PiDILL.TwoBuyer

#axioms_within_file [propext, Quot.sound]
