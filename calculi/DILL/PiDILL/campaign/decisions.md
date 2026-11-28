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

## Stops

| date | what was asked, and why only the reviewer can answer it | what went on meanwhile | the answer, in the reviewer's words |
|---|---|---|---|
