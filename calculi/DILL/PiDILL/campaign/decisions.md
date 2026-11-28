# πDILL: the decisions

One entry for each choice of the operator, in order, and one for each
word of the reviewer. The cost to reverse is *little* (a name, a place),
*a stage* (an encoding, the form of a goal, which results are goals) or
*the campaign* (the source, the system, what "holds" means, the axiom
policy).

## 2026-11-28 16:27 GMT. The target

* **The command's words**: the reviewer typed "start on the πDILL
  session types in Lean" in the session that owns `calculi/DILL/`; the
  operator ran the skill `calculus-campaign` on it, with the words
  "πDILL: the session-typed π-calculus of Caires and Pfenning (CONCUR
  2010) and Caires, Pfenning and Toninho (MSCS 2016), built on the
  existing Lean DILL in calculi/DILL".
* **The paper and its version**: L. Caires, F. Pfenning, B. Toninho,
  *Linear logic propositions as session types*, Math. Struct. in Comp.
  Science 26(3), 2016, read in the authors' copy ("Under consideration
  for publication in Math. Struct. in Comp. Science", received 5 March
  2013; 41 pages with an appendix of proofs), cited as **CPT**. Not
  taken: Caires and Pfenning, *Session types as intuitionistic linear
  propositions*, CONCUR 2010, LNCS 6269 (cited as **CP10**): the same
  system with the proofs only sketched; it is read beside CPT where CPT
  is unclear. Could not be got: the published MSCS version (behind a
  paywall); the numbering cited is that of the authors' copy, which has
  no LaTeX source to compile, so the numbers are read from the PDF.
* **The system**: πDILL, CPT Fig. 2 (p. 14): 17 typing rules for the
  synchronous π-calculus with binary guarded choice (CPT §2), over the
  types `1, ⊗, ⊸, &, ⊕, !`; typing closed under structural congruence
  (CPT p. 6). Left out: the classical system πCLL of CPT §5; the
  extensions in later papers (polymorphism, dependent types, recursion,
  the forwarder `[x↔y]` as a primitive rule).
* **The results aimed at**: the standing list where it applies (see
  `plan.md`, Q2); of CPT: the correspondence of typing derivations and
  DILL derivations (Fig. 3, the extraction); identity (Prop. 3.1);
  subject reduction (Thm 4.4) and the simulation it follows from
  (Thm 4.1); progress (Thm 4.5); proof reduction as process reduction
  (Thm 4.3). The request names no result.
* **The path**: adopted from the paper, on top of the DILL already in
  Lean (`calculi/DILL/`, its own campaign), which is reused, not
  transcribed again.
* **The place and the name**: `calculi/DILL/PiDILL/`, Lean modules
  `PiDILL.*` as a second library of the DILL package (its `lakefile.toml`),
  the campaign folder `calculi/DILL/PiDILL/campaign/`. Not taken:
  `calculi/PiDILL/` as a package of its own, the skill's default: it
  would import DILL as a dependency across packages, and this session
  works under the standing instruction to change no tracked file outside
  `calculi/DILL/`. Cost to reverse: little (a move of files).
* **The library**: this checkout of `proof-tools`, worktree
  `epic-mayer-95e017`, at `919342e`, on the remote's `main` at `51105ca`
  (an ancestor); toolchain `leanprover/lean4:v4.31.0`.
* **The source's files**: `cpt16.pdf` (556 280 bytes, from
  https://web.tecnico.ulisboa.pt/~bernardo.toninho/papers/mscs16-sess.pdf)
  and `cairespfenning10.pdf` (234 366 bytes, from
  https://www.cs.cmu.edu/~fp/papers/concur10.pdf), fetched 2026-11-28 for
  the survey of DILL's applications; kept untracked in
  `calculi/DILL/research/applications/sources/`, with their text in
  `text/`, and copied to `~/Lean/built/dill-applications/`. Not
  compiled (no LaTeX archive).
* **Pushing**: to `main` of `fairflow/proof-tools` with
  `git push origin HEAD:refs/heads/main`, as for the DILL campaign (the
  project's memory "proof-tools commits go to main").
* **Not touched**: every tracked file outside `calculi/DILL/`; the
  skill's files and the shared libraries (proposals go to
  `method-notes.md`). Only the reviewer contacts the authors.
* **Told to the reviewer**: in the session's output, at this commit:
  "πDILL campaign begun: source Caires, Pfenning and Toninho, MSCS 2016
  (authors' copy), Fig. 2, 17 rules; aims: the correspondence with
  DILL's derivations, identity, subject reduction, progress; place
  `calculi/DILL/PiDILL/`, reusing the Lean DILL."
* **Before this text was read**: the session had written the survey of
  DILL's applications (`calculi/DILL/research/applications/`), which
  picked πDILL and proposed three statements (its §4.1), and had read
  CPT §§1 to 4 for this campaign. A scratch file screened the named
  encoding (`plan.md`, "Choices of encoding").

## 2026-11-28 16:30 GMT. Stage 0: what holds, the axiom policy, the goals

* **Decided**: what holds is the family `Typ` as transcribed (into
  `Type`); every theory file within `[propext, Quot.sound]`; the goals
  G1 to G6 of `plan.md`, with normalisation once its source is read.
* **Not taken**: validity through DILL's phase semantics as what holds
  (it is reached by erasure and DILL's soundness, S3, already PROVED);
  Thm 4.2 and Church–Rosser as goals (`plan.md`, Q2).
* **Why**: the method's default; the DILL package's policy.
* **Rests on it**: every statement.
* **Cost to reverse**: the campaign (what holds, the policy); a stage
  (the goals).

## 2026-11-28 16:30 GMT. Stage 0: named syntax, and the source's tacit conventions made rules

* **Decided**: names are `Nat`, processes are named as in the source;
  each rule carries the distinctness of its conclusion's names
  (`names.Nodup`) and, where it binds a name, that name's absence from
  its conclusion (U1); `P{x/u}` is renaming with `x` not bound in `P`
  (U2); `≡α` by swapping (U3); typing modulo `≡` is an 18th
  constructor, `equiv`.
* **Not taken**: de Bruijn indices or locally nameless syntax (cheaper
  proofs, a transcription at one remove from Fig. 2); typing modulo `≡`
  as `∃ Q ≡ P, …` outside the family (equivalent if `≡` is a congruence
  preserved by renaming, a lemma; the constructor is the prose's own
  rule).
* **Why**: rule 1 of the skill, the rules as the source states them; the
  scratch screen of 16:26 (`plan.md`, "Choices of encoding").
* **Rests on it**: every Lean file of the campaign.
* **Cost to reverse**: a stage. Doubt: the binding lemmas of Prove
  (renaming against `≡α`, freshness) are the largest cost this choice
  brings; G3 may show it.

## 2026-11-28 17:03 GMT. A word of the reviewer: existing Lean, CSlib first

* **The words**: "I should point you to the Locus manager agent and the
  fairflow/locus GitHub repo cloned locally already, as materials we
  have already built refer to the pi-calculus as a bigraphical reactive
  system. I don't think we need to base this current development off
  bigraphs but it's relevant work and may contain ideas and
  implementation techniques esp visualisations that we can use either
  directly or indirectly. Also we are moving into territory that may
  already covered in whole or in part by CSlib. By default we should
  check that useful and growing Lean resource before every campaign. One
  option is to import theory from CSlib but that has risks as well as
  rewards. Please check this next"; then, while it was being done, "Do
  NOT build CSlib" (typed in this session).
* **What it is**: a command; and a correction to the method (CSlib to be
  checked before every campaign: method note 5).
* **What it changes**: nothing built. The check is `related-lean.md`;
  CSlib was read as source only and not built. The managing session of
  the reviewer's repository was asked what carries over.

## 2026-11-28 17:03 GMT. Stage 0, again: CSlib is not imported

* **Decided**: no import of CSlib; a labelled transition system or a
  bisimulation, where needed, is defined here in the shape of CSlib's
  `LTS`.
* **Not taken**: importing CSlib's `LTS` and bisimulation (Mathlib,
  `Classical.choice` against the bound, a toolchain six minor versions
  ahead, the module system; `related-lean.md`).
* **Why**: CSlib has no π-calculus, session types or intuitionistic
  linear logic at `8b510d0`; what it has would cost the axiom policy and
  the toolchain.
* **Rests on it**: the policy `[propext, Quot.sound]`; G4's route.
* **Cost to reverse**: a stage (a bridge to CSlib's `LTS` is a map, if
  the shapes are kept alike).

## 2026-11-28 18:50 GMT. A word of the reviewer: go on

* **The words**: "Ok continue with the π-calculus plan".
* **What it is**: a command: the campaign resumes after the toolchain
  exchange (which is with the Calculus campaign manager, and is not this
  campaign's).
* **What it changes**: nothing in the plan.

## 2026-11-28 18:53 GMT. G3 and the explorer handed to two agents

* **Decided**: subject reduction (G3) to one agent, by brief 2-2, along
  the source's route (Fig. 1's transition system, Prop. 2.5, Lemma A.1,
  the principal Lemmas A.2–A.10, Thm A.1), with equivariance of the
  typing under swapping as the one general lemma; the explorer (Adopt,
  steps 5 to 8) to a second agent, by brief 1-5 (18:56), modelled on
  DILL's own. Each writes only the files its brief names; the operator
  builds and runs their results before anything is recorded.
* **Not taken**: doing either in this session (its history is long, and
  was compacted once); a hypersequent-style auxiliary typing for G3
  (offered to the agent as the other route).
* **The explorer's `equiv` move** carries a certificate of `≡ₛ` as data,
  checked by a function proved sound: `≡ₛ` is not decided here.
* **Cost to reverse**: none; the briefs are the record.

## 2026-11-28 19:00 GMT. Run: a one-step function, sound, at level 1

* **Decided**: `reducts : Proc → List Proc` (`PiDILL/Run.lean`) puts the
  process in a standard form `(νn⃗)(G₁ ∣ … ∣ Gₖ)` and tries every ordered
  pair of threads against RC, R!, RL, RR. A restriction is pulled out of
  a parallel composition only where Sν∣ allows it as it stands; where it
  does not, nothing is listed. `reducts_sound` (PROVED): every process
  listed is a reduct. Completeness up to `≡` is REFUTED for this function
  (`not_reducts_complete`, a process whose restriction must be renamed
  before it moves).
* **Not taken**: renaming bound names to fresh ones in the standard form,
  which would make the function complete on more processes and the proof
  of soundness longer (`swap` lemmas in the standard form); deciding
  `⟶` (OPEN: whether a complete function exists here was not asked).
* **The typed reading**: `run_typed` (PROVED) says that, given G3, every
  process of a run from a typed process is typed at the same judgment;
  it takes `SubjectReduction` as a hypothesis, so it is as strong as G3,
  which is OPEN.
* **Not in CSlib's shape yet**: the one-step function is the transition
  relation of an `LTS` with the one label τ; the bridge was not written.
* **Cost to reverse**: none.

## 2026-11-28 19:04 GMT. Normalisation: its source read, G7 stated

* **The source's file**: `esop12-logrel.pdf` (347 320 bytes, from
  https://web.tecnico.ulisboa.pt/bernardo.toninho/papers/esop12-logrel.pdf),
  fetched 2026-11-28 19:03 GMT into `~/Lean/built/dill-applications/sources/`,
  its text beside it in `../text/`; public material, under the reviewer's
  standing word.
* **Confirmed**: Thm 4.17 (Termination), "If Γ ; Δ ⊢ P :: T then P ⇓",
  `P ⇓` meaning no infinite reduction path (p. 545); the type system and
  reduction are CPT's.
* **Decided**: the statement `Termination` (G7) in the source's form.
  **Not taken**: `Acc (fun Q P => P ⟶ Q) j.proc`, stronger
  constructively, and not what the source states.
* **Cost to reverse**: none.

## 2026-11-28 19:08 GMT. A deadline from the directing session: the toolchain move

* **What**: the Calculus campaign manager moves `proof-tools` to Lean
  v4.36.0 from 23:59 tonight, at the reviewer's word to it (its plan,
  `~/Lean/built/toolchain-plan/toolchain-plan-v2.md` §8). This campaign
  commits and pushes what is built by 23:30, and does not rebase onto
  `main` after 23:59 until that session reports.
* **Agreed** (amended at that session's word, 19:10 GMT): a repair
  inside `calculi/DILL` that v4.36.0 needs is made in its fresh clone,
  `~/Lean/v4.36.0/proof-tools/calculi/DILL/`, where there is a v4.36.0
  build to test it, and committed by that session; or sent to it as a
  patch under `~/Lean/v4.36.0/patches/`. A repair that would change a
  statement waits for the reviewer. Changed pins are read here. The
  kernel's times are measured again after the move.

## 2026-11-28 20:35 GMT. G5 and G6 not stated in this campaign

* **Decided**: Thm 4.1 (simulation of reduction by proof conversion,
  G5) and Thm 4.3 (proof reduction is process reduction, G6) are left
  unstated: OPEN, not attempted.
* **Why**: both are statements about a relation on derivations that the
  source gives in Figs 4–7 (computational, cut, commuting and cut!
  conversions), which come through the text extraction as broken
  layout and would be transcribed from the figures, then read back,
  before any statement; that transcription is a stage's work, and the
  toolchain move tonight closes the day. What they add at the level of
  processes is in hand: G3 is PROVED, and its principal Lemmas A.2–A.10
  (`PiDILL/Principal.lean`, `PiDILL/Continuation.lean`) are the
  process-level content of Fig. 4's squares.
* **Not taken**: stating them over `Typ` without the figures; that
  would be a statement not read from the source (rule 1).
* **Cost to reverse**: a campaign of its own, beginning with the
  transcription of Figs 4–7.

## 2026-11-28 20:40 GMT. A word of the reviewer: ≡ made algorithmic; a realistic protocol

* **The words**: "ok, send me the closing page when it's done but you
  need to port, import, define and make algorithmic the ≡ relation,
  that's a big gap in the formalisation so far.  If you can find a more
  realistic, useful specification of a protocol using πDILL than the
  examples used so far that would be interesting.  My hope is that this
  work will bring a formal strength to existing protocol specification
  and verification efforts, and also teach us here how the methodology
  works in the "real world".  feasible?"; then "I should have said,
  port, import OR define AND make algorithmic!"
* **What it is**: two commands, and a statement of purpose.
* **What it changes**: two new goals after the closing page. **G8**: a
  decision procedure for `≡ₛ`, `scongB P Q = true ↔ P ≡ₛ Q`, by a normal
  form; the method (not code) is taken from one of the reviewer's own
  repositories, which is not public; CSlib has no π-calculus. **G9**: a protocol of the
  literature on session types, beyond the source's examples, specified
  and checked in πDILL. Both begin after the toolchain move tonight, so
  that their builds are on v4.36.0.

## 2026-11-28 20:58 GMT. A word of the reviewer, relayed: G8 in the shape of lean-certify

* **The words** (to the directing session, 21:00 by its clock, relayed
  in full): "as usual we could consider folding the ≡ into a
  lean-certify campaign so proofs can run much more quickly and their
  outputs could be batched to a certification process."
* **Decided**: yes. G8 in three layers: G8a, a certifier for `≡` whose
  certificates are the explorer's `SCc` (its checker's soundness is
  already PROVED, `Cong.lean`); G8b, a certifier against `≡` by
  invariants, incomplete, its gaps flagged; G8c, `SCongDecider` as
  stated, the complete half. An untrusted compiled producer, an
  `Engine`, and a tactic that closes `P ≡ₛ Q` goals from a certificate
  found at elaboration time. Batching (`certify_chunks`) with G9.
  Stated in `Statements.lean` (375425e) before any proof; the agent of
  brief 2-3 told the same at 20:57.
* **Not taken**: only the decider (G8c), whose search would run in the
  kernel.
* **Cost to reverse**: none.

## 2026-11-28 21:30 GMT. A word of the reviewer, relayed: two times, not one

* **The words** (to the directing session, 21:27, relayed in full):
  "returning to our muttons on the campaigns: you have understood and
  your assistants that the purpose of lean-certify is to use a
  compiled, rapid checker/theorem prover/refutation engine to find
  results, and to have a route to check those results in the kernel at
  a more convenient time, preferably (if they happen at the same time
  there is likely to be less, if some, gain)."
* **Decided**: around G8's certifiers, in this order: a compiled runner
  that answers questions about `≡` (one or a file) and keeps the
  certificates; a generated file of facts, certified in chunks later,
  with its script; a status **found** (found by the compiled engine,
  not yet checked by the kernel) apart from PROVED; the two times and
  the certificate sizes measured separately; the tactic `scong` last.
  Passed to the agent of brief 2-3 at 21:30.
* **Cost to reverse**: none.

## 2026-11-28 21:34 GMT. A word of the reviewer: both orders of time

* **The words** (typed in this session): "one point is that it may be
  much quicker to check a found proof or refutation in the Lean kernel
  than to search via the kernel first; so there may well be value in
  combining search with certification.  But logically we can and may
  want to separate them.  So take this into account but no reverse
  ferrets please."
* **What it changes**: nothing in the order decided at 21:30. Both
  uses stand: finding now and certifying later (the runner, the fact
  file in chunks), and finding then certifying at once (the tactic
  `scong`, or the runner certifying as it goes), which is still far
  quicker than a search in the kernel. The measurements of the two
  times, taken apart, show what combining them costs.
* **Cost to reverse**: none.

## 2026-11-28 21:42 GMT. G8 received, built again, recorded

* **Received** from the agent of brief 2-3 and its four amendments:
  G8a, G8b, G8c PROVED; producer, runner `pidillcong`, the file of facts
  and its script, the tactic `scong`. Built again by the operator: the
  whole library and the binary (135 jobs), the axioms of the three
  terms `[propext, Quot.sound]`, four screens of the operator's own run
  through the decider, the runner's answers on the corpus equal to the
  kept file.
* **The executable** `pidillcong` (root `PiDILL.CongRun`) is entered in
  `calculi/DILL/lakefile.toml`, now that its module exists and builds.
* **Kept as a finding, not a defect**: the kernel checks an `SCc`
  certificate more slowly than it runs the decider (method note 8). A
  certificate of the matching alone, not of every step, is the obvious
  next format; not built.
* **Cost to reverse**: none.

## 2026-11-28 22:05 GMT. A word of the reviewer: G9 now, and the tutorial rewritten

* **The words**: "start G9 now and please update the tutorial to
  accompany the Lean exercises.  The current tutorial does't mention G8
  yet; and we should plan to include G9 and write up a fresh
  introduction to the algorithm and explain at a high level how it is
  formalised, tested, explored through the explorer tools.  Assume I
  have little experience of session types and the algorithms which the
  community is interested in verifying.  Treat me as a 2nd year MSc
  student delving into the π-calculus, linear logic and session types
  for the first time."
* **Decided**: G9 to a fresh agent by brief 2-4: the Two-Buyer protocol
  (Honda, Yoshida, Carbone, POPL 2008), its source fetched and read
  first, in πDILL in a tree-shaped binary form with delegation; its
  statements written and screened before any proof. The tutorial to
  the agent of brief 1-5 (which wrote the explorer and the first page):
  a fresh introduction for a reader new to the π-calculus, linear logic
  and session types; G8 added; a place for G9, filled when G9 lands;
  the exercises file brought into step with it.
* **Cost to reverse**: none.

## 2026-11-28 22:21 GMT. G9 received, built again, recorded

* **The sources fetched** by the agent of brief 2-4, public, under the
  reviewer's standing word, now in `~/Lean/built/dill-applications/sources/`:
  `hyc-popl08.pdf` (340 988 bytes, from
  https://www.doc.ic.ac.uk/~yoshida/multiparty/multiparty.pdf),
  `cp-forte16-hal-01432929.pdf` (671 633 bytes, from
  https://inria.hal.science/hal-01432929/document),
  `cp-arxiv-1407.4242.pdf` (517 430 bytes, from
  https://arxiv.org/pdf/1407.4242v1.pdf; not used). The JACM copy could
  not be got (404).
* **Decided** (the agent's, kept): the medium rendering of Caires and
  Pérez, not delegation (`statements.md`, G9).
* **Built again**: the whole library (98 jobs), the axioms of each G9
  theorem, the exercise `Play/TwoBuyer.lean` without error.
* **OPEN**: the untypability of the cyclic system; it needs an
  inversion lemma the campaign does not have.
* **Cost to reverse**: none.

## Stops

| date | what was asked, and why only the reviewer can answer it | what went on meanwhile | the answer, in the reviewer's words |
|---|---|---|---|
