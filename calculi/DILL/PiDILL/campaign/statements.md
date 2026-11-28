# πDILL: the statements

Each goal as a named Lean statement (`PiDILL/Statements.lean`), with its
source, its status, and its screening.

**Read back** on 2026-11-28 by a cold reader given an extract of the
definitions and statements with comments removed and the statements
named T1–T8 (S0, G1a, G1b, G1c, G2, G2′, G3, G4 in that order), and
nothing else. Each reading agrees with the source's item, as said under
each statement. Its other remarks:

* a cut-free typing may still use `equiv`, so may contain `ν` and `∣`
  that `≡` introduced: intended (`cutFree` counts Tcut and Tcut! only,
  and erasure of such a typing has no cut);
* T!R allows `y = x` (`!x(x).Q`), and Tcut! checks `y` against `Γ` only,
  unlike the other binding rules: harmless up to `≡α`, and as the source
  writes them (U1 asks freshness only of names that a rule's conclusion
  could capture);
* `bn` counts binders at every depth, so U2's side conditions are
  stronger than needed; `≡α` makes up the difference;
* G1c needs cut elimination and identity expansion, since cut formulas
  may contain atoms, `⊤` or `0`: the route already planned;
* G3 will need weakening and renaming lemmas for `Typ`.

Status on 2026-11-28: S0, G1a, G1b, G1c, G2, G3, G4, G8a, G8b, G8c PROVED; G2′ REFUTED (proved false); G7 OPEN; G5, G6 not stated.

The definitions the statements use (`PiDILL/Statements.lean`):
`isSession` (no atom, `⊤`, `0`), `Typ.cutFree` (no Tcut, no Tcut!),
`Fam.inPi` (a DILL derivation with no init, ⊤R or 0L), `Proc.isGuard`
(an output, input, choice or case at the top), `nus`, `Live`.

### S0. Free names are declared (ours)

    ∀ j : PJ, Typ j → ∀ n ∈ j.proc.fn, n ∈ j.names

`FnDeclared`. **PROVED**: `PiDILL.fnDeclared` (`PiDILL/Basic.lean`), from the stronger invariant `fn_typed`: a free name of a typed process is its channel, an unrestricted name, or a linear name of a type other than `1`. Read back, agrees ("looks true"). No item of the source: the second transcription found
that T1L and T!R rely on it and the source states it nowhere. OPEN.
Screened: on the source's typings `client`, `system`, `sharedOne` the
free names (`[0, 0, 0]`, `[]`, `[]`) are among the declared ones.

### G1a. Soundness

    ∀ j : PJ, Nonempty (Typ j) → Valid j.seq

`Soundness`. Read back, agrees. CPT p. 13 (the rules are DILL's, erased); by `Typ.erase`
and DILL's S3. **PROVED**: `PiDILL.soundness` (`PiDILL/Results.lean`),
within `[propext, Quot.sound]`.

### G1b. Extraction

    (Γ Δ : List Hyp) → (z : Name) → (C : Form) → (Γ ⨾ Δ ⊢ 0 ∷ z ⦂ C).names.Nodup →
      (d : Fam true (tys Γ ⨾ tys Δ ⟹ C)) → d.inPi = true →
      (P : Proc) × { t : Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C) // t.erase = d }

`Extraction`. **PROVED**: `PiDILL.extraction` (`PiDILL/Identity.lean`), by structural recursion on the DILL derivation; the kernel computes it (`decide +kernel` on instances with ⊗, cut, !, copy, ⊸). Read back, agrees: erasure onto the derivations with no init, ⊤R, 0L. CPT Fig. 3. The process in the judgment of the hypothesis
is a placeholder: only its names are asked to be distinct. OPEN.

### G1c. Completeness for session types

    ∀ Γ Δ z C, (Γ ⨾ Δ ⊢ 0 ∷ z ⦂ C).names.Nodup → (every formula of C, Γ, Δ a session type) →
      Derivable (tys Γ ⨾ tys Δ ⟹ C) → ∃ P, Nonempty (Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C))

`Completeness`. Read back, agrees. Route: DILL's cut elimination (S8), init at atoms only
(S11; no atoms, so no init), the subformula property (S12; no `⊤`, `0`),
then G1b. **PROVED**: `PiDILL.completeness` (`PiDILL/Completeness.lean`),
by that route; the one new lemma is `inPi_lift` (a cut-free derivation
with init at atoms only, every formula of which is a subformula of a
session type, has no init, ⊤R or 0L).

### G2. Identity

    (Γ : List Hyp) → (x y : Name) → (A : Form) → isSession A = true →
      (Γ ⨾ [(x, A)] ⊢ 0 ∷ y ⦂ A).names.Nodup →
      (P : Proc) × { t : Typ (Γ ⨾ [(x, A)] ⊢ P ∷ y ⦂ A) // t.cutFree ∧ ∀ n ∈ P.fn, n = x ∨ n = y }

`Identity`. **PROVED**: `PiDILL.identity` (`PiDILL/Identity.lean`), by recursion on the type, fresh names above the judgment's largest; the kernel computes it. Read back, agrees. CPT Prop. 3.1, at any `Γ` (the source has `Γ = ·`; G1b's
route needs it at any `Γ`). The source says the process contains
*exactly* the free names `x, y`; this statement says *among*, because:

### G2′. "Exactly", at A = 1: expected REFUTED

    ∀ x y, x ≠ y → ∃ P, Nonempty (Typ ([] ⨾ [(x, 𝟏)] ⊢ P ∷ y ⦂ 𝟏)) ∧ x ∈ P.fn ∧ y ∈ P.fn

`IdentityExactAtOne`. Screened by hand: the only rules that consume
`x:1` and provide `y:1` are T1L and T1R, which put neither name into the
process, and `≡` keeps the free names; so every such `P` has no free
name. **REFUTED**: `PiDILL.not_identityExactAtOne`, at `x = 0`, `y = 1`, by `fn_typed`.
Read back: the reader found it false at every `x ≠ y`, unprompted, by two
lemmas: a channel of type `1`, provided or used, never occurs free in a
typed process.

### G3. Subject reduction

    ∀ Γ Δ P Q z C, Nonempty (Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C)) → P ⟶ Q → Nonempty (Typ (Γ ⨾ Δ ⊢ Q ∷ z ⦂ C))

`SubjectReduction`. Read back, agrees. CPT Thm 4.4. `Nonempty`: a typing is data and a
reduction is a proposition, so the typing of `Q` is asserted to exist.
**PROVED**: `PiDILL.subjectReduction` (`PiDILL/Continuation.lean`), by
an agent ([brief-2-2.md](brief-2-2.md), 18:53 to 20:29 GMT), built again
by the operator with the whole library (73 jobs), `#print axioms`
`[propext, Quot.sound]`. The source's route: the transition system of
Fig. 1 (`PiDILL/LTS.lean`), Prop. 2.5 (`PiDILL/Harmony.lean`: `≡` keeps
transitions; every reduction is a τ-transition followed by `≡`),
equivariance of typing under swapping (`Typ.swap`), part of Lemma A.1
(`Typ.label`), the principal Lemmas A.2–A.10 (`PiDILL/Principal.lean`,
`Continuation.lean`), Thm A.1 (`sr_trans_of`). Two divergences of the
auxiliary transition system from Fig. 1, which the statement does not
mention: transitions are closed under `≡α` on the source, and the input
rule takes its continuation up to `≡`; both are transitions of Fig. 1
up to `≡`, and G3 is stated over `⟶` alone. Screened: the first
reducts of `system` and `sharedOne` are typed (`PiDILL/SRExamples.lean`).

### G4. Progress

    ∀ P x, Nonempty (Typ ([] ⨾ [] ⊢ P ∷ x ⦂ 𝟏)) → Live P → ∃ Q, P ⟶ Q

`Progress`. Read back, agrees; the reader notes that `(νu)(!u(y).0 ∣ 0)` is typable, does not reduce and is not live, as the statement needs. CP10 Thm 5.8; CPT Thm 4.5, whose "terminated, or a
composition of replicated servers" is read as "not live" (CPT Lemma
A.11). OPEN. Screened: `Live` of the closed system of p. 9 needs the
sent name's restriction pulled out first, `(νs)(νtea)(SrvBody ∣ s⟨tea⟩.…)`;
the witness is `[s, tea]`, not `[s]`, which a first try got wrong.
**PROVED**: `PiDILL.progress` (`PiDILL/Progress.lean`), by the agent of
brief 2-2 (20:32 to 20:47 GMT), built again by the operator with the
whole library (78 jobs), `#print axioms` `[propext, Quot.sound]`. The
source's route: Lemma 4.3 / A.11 as `pg_claim` (a typed process with a
top-level guard, or a goal other than `1`, has a τ-transition, a visible
action on another name, or the action its type promises on its
channel), then Lemma A.1 and the "if" half of Prop. 2.5.2
(`pg_tau_red`, `PiDILL/ProgressTau.lean`). Screened: `system_live`,
`system_progress` (`PiDILL/ProgressExamples.lean`).

### Not yet stated

G5 (Thm 4.1) and G6 (Thm 4.3): they need the conversions of CPT
Figs 4–6 as a relation on DILL derivations, a further transcription.
Normalisation (standing entry 4) is now stated, as G7 below.

### G7. Termination

    ∀ j : PJ, Nonempty (Typ j) → ¬ ∃ f : Nat → Proc, f 0 = j.proc ∧ ∀ n, f n ⟶ f (n + 1)

`Termination`. Pérez, Caires, Pfenning, Toninho, *Linear logical
relations for session-based concurrency*, ESOP 2012, Thm 4.17 (p. 546),
with `P ⇓` "no infinite reduction path from P" (p. 545), proved there by
a logical predicate on types. Stated in the source's form, not as `Acc`
(which is stronger without classical logic). Read back cold (19:06
GMT, given the definitions and the statement without comments): agrees,
"strong normalisation of well-typed processes", ESOP 2012 Thm 4.17,
unprompted; it also called the form "a classical formulation (Acc)",
which it is not (it is the negation of an infinite path, weaker than
`Acc` without classical logic). OPEN,
and expected to stay OPEN within this campaign's budget (the plan).
Screened: `untyped_loop` (`PiDILL/Screen.lean`, PROVED): the untyped
`x⟨a⟩.0 ∣ !x(z).x⟨z⟩.0` reduces to itself, so the hypothesis of typing
is what the statement rests on; that process is not typable, by hand
(T!R provides `x`, so the server's body cannot use it), not in Lean.

## Run (`PiDILL/Run.lean`)

Not read back: they are statements about a function of ours, not items
of the source.

### R1. Every process listed is a reduct

    ∀ P Q, Q ∈ reducts P → P ⟶ Q

`reducts_sound`. **PROVED**, within `[propext, Quot.sound]`.
Screened by the kernel on the source's systems (`PiDILL/RunTest.lean`):
the system of p. 9 runs in three communications to
`(νs)(νtea)(νcc)(νrc)(0 ∣ (0 ∣ 0))`, which has no reduct; the replicated
server with one client runs in four reductions (R!, then the session) to
the replicated server alone, which has none.

### R2. A run is a chain of reductions

    ∀ n P, Steps (run n P)

`run_steps`. **PROVED**.

### R3. With G3, a run stays typed

    SubjectReduction → Nonempty (Typ (Γ ⨾ Δ ⊢ P ∷ z ⦂ C)) →
      ∀ n, ∀ Q ∈ run n P, Nonempty (Typ (Γ ⨾ Δ ⊢ Q ∷ z ⦂ C))

`run_typed`. **PROVED** as a conditional; and without its hypothesis,
since G3 is PROVED: `typedRun` (`PiDILL/TypedRun.lean`), with every
process of the run of the system of p. 9 typed (`system_run_typed`).

### R4. Completeness of the function, up to `≡`

    ∀ P Q, P ⟶ Q → ∃ Q' ∈ reducts P, Q' ≡ₛ Q

`ReductsComplete`. **REFUTED**: `not_reducts_complete`, at
`(νa)x⟨a⟩.0 ∣ x(z).a⟨a⟩.0`, whose restriction must be renamed before it
can move over a receiver in which `a` is free.

## The explorer (`PiDILL/Move.lean`, `PiDILL/Cong.lean`)

### S1. The soundness of the moves

    S.SoundT Typ

`step_sound`: each move that applies is a rule of `Typ` applied to the
typings of its premises. **PROVED** (a definition into `Type`). Tested:
the seven typings of `Source.lean` built with the tactic `pimove` map out
to the terms of `Source.lean`, by `rfl` (`PiDILL/MoveTest.lean`).

### S2. `step` refuses no instance of a rule

    ∀ j : PJ, Typ j → Nonempty (Der S j)

`famToDer`. **PROVED**, for every permutation of the linear zone; its
T!L case needs `rename_cancel` and S0.

### The certificates of `≡ₛ`

    SCc.check c = some (P, Q) → P ≡ₛ Q        P ≡ₛ Q → ∃ c, SCc.check c = some (P, Q)

`SCc.check_sound`, `SCc.complete`. **PROVED**. All within
`[propext, Quot.sound]` (`#axioms_within_file`; built again by the
operator, 19:25 GMT on 2026-11-28).

## G8: structural congruence, algorithmic (the reviewer's words of 20:40 and 21:00)

In the shape of lean-certify (the reviewer, 21:00: "fold the ≡ into a
lean-certify campaign so proofs can run much more quickly and their
outputs could be batched to a certification process"). Stated in
`PiDILL/Statements.lean`; screened by the table of brief 2-3.

    SCongSpec  := Proc × Proc          SCongHolds s := s.1 ≡ₛ s.2

**Statuses for G8's results.** Besides PROVED, REFUTED and OPEN, a
congruence or a refutation of one may be **found**: answered by the
compiled engine, its certificate kept, not yet checked by the kernel.
It is PROVED (or REFUTED) only once the kernel has checked the
certificate, at the later time (the reviewer, 21:27).

### G8a. A certifier for `≡`

    SCongCertifier := Certify.Certifier SCongSpec SCc SCongHolds
      -- check : SCongSpec → SCc → Bool,  sound : check s c = true → s.1 ≡ₛ s.2

Certificates: `SCc` terms (`PiDILL/Cong.lean`), a proof of `≡ₛ` as
data, a constructor for each clause of Def. 2.2 and each renaming axiom
of `≡α`, at a position. With an untrusted producer that finds them.
OPEN.

**Measured by, besides the type** (which the checker that always answers
`false` inhabits; the directing session's reading of 375425e):

* the checker is `SCc.check`: `K.check s c = true ↔ c.check = some s`;
* `SCongCertifierComplete K` (`Statements.lean`): every true question
  has a certificate that `K` accepts. From `SCc.complete`; it rules out
  the trivial checker. It is the completeness of the format, not of a
  producer: that a producer finds a certificate whenever `P ≡ₛ Q` is
  G8c's `←`;
* acceptance tests pinned: the congruences written by hand in
  `Source.lean` and `SRExamples.lean`, each closed by a certificate;
  one corrupted certificate refused.

**PROVED** (2026-11-28, by the agent of brief 2-3, built again by the
operator with the whole library, 135 jobs, `#print axioms`
`[propext, Quot.sound]`): `scongCertifier : SCongCertifier`
(`PiDILL/SCCertifier.lean`), its checker `c.check == some s`
(`cd_scongCertifier_check_iff`), and
`cd_scongCertifier_complete : SCongCertifierComplete scongCertifier`.
Lints R2, R3 pass; a corrupted certificate is refused (`SCTest.lean`).
The hand-written congruences of `Source.lean` and `SRExamples.lean`
are closed by certificates found by the compiled producer.

### G8b. A certifier against `≡`

    SCongRefuter R := Certify.Certifier SCongSpec R (fun s => ¬ s.1 ≡ₛ s.2)

`R`, the refutation certificates, of the agent's design: invariants of
`≡ₛ` on which the two sides differ (free names, the multiset of guards
with binders forgotten, counts of restrictions). Expected incomplete:
what it does not settle is a flag, not a failure. OPEN.

**Measured by, besides the type** (which `R := Empty` inhabits): `R`
named, with the invariants it compares; a pinned list of the pairs it
refutes and of the pairs it leaves flagged, so that its incompleteness
is on record as data (the false rows of brief 2-3's table among them);
one wrong refutation certificate refused.

**PROVED**: `scongRefuter : SCongRefuter SCr` (`SCCertifier.lean`).
`SCr` has three reasons: `fn n` (a name free on one side only),
`count g d` (different numbers of prefixes of kind `g` at depth `d`,
invariant by `cd_cnt_scong`), and `nf` (G8c's decision answers false),
the last making it complete (`cd_scongRefuter_complete`). Pinned
(`SCTest.lean`): the cheap reasons settle `!x(y).0 ∣ !x(y).0` against
`!x(y).0` and `(νx)x⟨x⟩.0` against `x⟨x⟩.0`; they leave flagged one
binder against two, `x(y).y⟨y⟩.0` against `x(y).x⟨y⟩.0`, and
`x⟨y⟩.z⟨y⟩.0 ∣ z⟨y⟩.0` against `z⟨y⟩.x⟨y⟩.0 ∣ x⟨y⟩.0`, which `nf`
refutes. A wrong refutation is refused.

### G8c. `≡` decided

    SCongDecider := { f : Proc → Proc → Bool // ∀ P Q, f P Q = true ↔ P ≡ₛ Q }

The complete half: the normal form's invariance under every clause of
`≡ₛ`. With it, G8b can be made complete. **PROVED**: `scongDecider`
(`PiDILL/CongDecide.lean`), `cd_scongB_iff : scongB P Q = true ↔ P ≡ₛ Q`,
through a nameless form and its congruence `TC`
(`cd_scong_iff_tc`, `PiDILL/CongDB.lean`; `CD.cd_decT_iff`,
`PiDILL/CongNF*.lean`): restrictions pulled out at each level, `0` and
unused restrictions dropped, levels matched up to a permutation of
binders and threads by an exhaustive search. Every screen of brief 2-3
answers as expected (`CongDecideTest.lean`, by `decide +kernel`), and
four more run by the operator. There is a `Decidable (P ≡ₛ Q)` instance.

**The two times, measured** (by the agent of brief 2-3; not taken
again by the operator, who checked only that the runner's answers on
the corpus equal the kept file) (17 pairs: the brief's screens and the
congruences written by hand in `Source.lean` and `SRExamples.lean`;
`SCFound.tsv`, `SCFacts.lean`). Every pair has reached both times:
found by the compiled runner `pidillcong`, then checked by the kernel
from the kept certificates in chunks of 4 (`certify_chunks`; the file of
17 facts builds in about 1.8 s); 13 congruences PROVED, 4 REFUTED, none
left at found. Finding took microseconds to about a millisecond a pair,
compiled. **The finding that was not expected**: the kernel checks an
`SCc` certificate 1 to 7 times more slowly than it runs the proved
decider on the same pair (the largest, 206 steps: 68 ms against 9 ms),
because every step of an `SCc` carries whole processes, which `check`
rebuilds and compares at each `trans`. So for `≡ₛ` on these sizes the
proved decider in the kernel is the quicker way to a kernel-checked
answer; a certificate pays where the search is costly, and this one is
cheap.

## G9: the Two-Buyer protocol (`PiDILL/TwoBuyer.lean`, `TwoBuyerProofs.lean`)

Honda, Yoshida, Carbone, POPL 2008, §2.3 (p. 275), the global type
§3.2 (p. 277); rendered as in Caires and Pérez, FORTE 2016 (Def. 7, the
medium; Example 2; Thm 4): a fourth process, the **medium**, holds one
session with each party, so the sessions form a star, a tree of cuts.
Delegation was weighed and not taken: πDILL has neither free output of
a held channel nor a forwarder, so Buyer1 would stay in as a relay.
What the rendering changes of the protocol: every message goes through
the medium (two communications each); no data (each value a fresh
channel of type `1`); Buyer1's share a choice, "half" or "less", which
stands in for the test `quote − contrib ≤ 99`; synchronous, where HYC is
asynchronous; no recursion. By the agent of brief 2-4, built again by
the operator with the whole library (98 jobs); `#print axioms`
`[propext, Quot.sound]` on each.

| statement | name | status |
|---|---|---|
| each party and the medium typed | `PartiesTyped`, `tb_partiesTyped` | PROVED |
| the system typed at `·; · ⊢ − :: z:1`, either share | `TwoBuyerTyped`, `tb_typed` | PROVED |
| session fidelity: every multi-step reduct typed at the same judgment (from G3) | `TwoBuyerFidelity`, `tb_fidelity` | PROVED |
| deadlock freedom: every live reduct reduces (from G4) | `TwoBuyerDeadlockFree`, `tb_deadlockFree` | PROVED |
| every process of the run typed | `TwoBuyerRunTyped`, `tb_runTyped` | PROVED |
| the accept branch: 14 reductions, then nothing left, the address and date exchanged | `TwoBuyerAcceptRun`, `tb_acceptRun` | PROVED |
| the quit branch: 10 reductions, the address and date never sent | `TwoBuyerQuitRun`, `tb_quitRun` | PROVED |
| each run ends `≡ 0` | `TwoBuyerEndsInNil`, `tb_endsInNil` | PROVED |
| the system `≡` CP's flat form | `TwoBuyerFlat`, `tb_flat` | PROVED (from `pidillcong`'s certificates) |
| the two shares give systems not `≡` | `TwoBuyerSharesDiffer`, `tb_sharesDiffer` | PROVED (a refutation certificate) |
| HYC's cyclic three-session system is not typable | `TwoBuyerCyclicUntypable` | OPEN: needs an inversion from a typing up to `≡` to a cut tree; the argument is in prose in `TwoBuyerProofs.lean`. The cyclic system itself runs the protocol peer to peer without getting stuck: what it lacks is a typing, not progress |

**Stated after the directing session's check of 15d6ad0**, before any
proof, in a commit of their own:

| statement | name | status |
|---|---|---|
| every process of each run but the last is live, so deadlock freedom applies to the protocol's own states | `TwoBuyerRunLive`, `tb_runLive` (`TwoBuyerLive.lean`); with it `tb_runReduces`: each reduces, by G4 | PROVED (by the operator, after the statement's own commit `1e0917f`) |
| the last process of each run has no reduction at all, not only none that `reducts` lists | `TwoBuyerEndStuck`, `tb_endStuck` (`TwoBuyerLive.lean`): `≡ 0`, and `0` has no τ-transition (Prop. 2.5, `red_trans`; `Trans.nil_inv`) | PROVED |

"Session fidelity" as proved is: every reduct of the closed system is
typed at `z:1`. That each party's session is still described by its
type after a step is what subject reduction means; no theorem here
names a party's session type after a step.

The `≡` questions of the protocol (10) went to the compiled runner
`pidillcong`: 9 yes, certificates of 54 to 793 steps, each found in at
most 10 ms; 1 no; none flagged; all checked by the kernel later from
`TwoBuyerFacts.lean` (24 s). Not read back: G9's statements are of a
protocol of ours over the source's, and were screened by its runs.
