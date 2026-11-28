# πDILL: brief 2-4, a protocol of the literature (G9)

To an agent of the campaign, from its operator, 2026-11-28 (the time of
its commit), at the reviewer's words: "If you can find a more
realistic, useful specification of a protocol using πDILL than the
examples used so far that would be interesting.  My hope is that this
work will bring a formal strength to existing protocol specification
and verification efforts" (20:40), and "start G9 now" (22:05).

## The task

Specify the **Two-Buyer protocol** in πDILL, type it, run it, and
derive from the campaign's theorems what the session-types literature
claims for it: that each party follows its protocol (session fidelity)
and that the system does not get stuck (deadlock freedom), at the
`·; · ⊢ P :: x:1` judgment of G4.

The protocol (Honda, Yoshida and Carbone, *Multiparty asynchronous
session types*, POPL 2008, §2; the journal version JACM 63(1), 2016):
Buyer1 sends a book title to Seller; Seller sends a quote to Buyer1 and
Buyer2; Buyer1 tells Buyer2 how much it will contribute; Buyer2 either
accepts, sending an address to Seller and receiving a delivery date, or
quits. **Read the source first** (rule 1): fetch a public copy (the
reviewer's standing word permits downloads of public papers; record
each file's name, address and size in your report), and take the
protocol's steps from it, not from this summary. A binary-session
rendering in the linear-logic style is in Caires and Pérez,
*Multiparty session types within a canonical binary theory, and
beyond*, FORTE 2016 (also public); read it for how others put a
multiparty protocol into a πDILL-like system.

## What base πDILL cannot say, and how to meet it

Say each of these plainly in the files, as a divergence from the
source's protocol, with the choice made:

* **No data.** Session types here carry channels and choices, not
  values: a title, a price or an address is a type `1` sent as a fresh
  channel (as CPT does, p. 9, `N = I = 1`). Where the protocol's
  behaviour depends on a value (Buyer2's decision depends on the
  share), model the value by a finite choice (`⊕`/`&`, e.g. "share
  covers half" against "share covers less"), so that the decision is a
  branch of the protocol.
* **No recursion.** The protocol as given has none; keep it so.
* **A tree of sessions, not a cycle.** πDILL composes processes only
  by a cut on one channel, so the sessions between parties form a
  tree; three parties pairwise connected (Seller–Buyer1, Seller–Buyer2,
  Buyer1–Buyer2) are a cycle, and not typable. This is the logic's
  deadlock freedom at work, and a finding to record: find a
  tree-shaped rendering, e.g. Seller–Buyer1 and Buyer1–Buyer2, with
  Buyer1 **delegating** (sending, by ⊗) its session with Seller to
  Buyer2 for the last part, or a mediator, as Caires–Pérez do. Say
  which you take and why, and what of the original protocol it changes.
  Prove the cyclic three-session version untypable if you can at
  reasonable cost (it is a statement worth having: REFUTED as typable);
  otherwise leave it as an OPEN statement with the argument in prose.

## Statements first

Before any proof, write in a new file `PiDILL/TwoBuyer.lean`:

* the session types of each channel, as `Form`s, with comments in the
  protocol's words;
* the processes `Seller`, `Buyer1`, `Buyer2` and the system;
* the statements, as named `Prop`s or types, e.g.
  `TwoBuyerTyped : Nonempty (Typ ([] ⨾ [] ⊢ system ∷ z ⦂ 𝟏))`, and
  the corollaries from `subjectReduction`, `progress` and `typedRun`
  (every reduct typed; every live reduct reduces);
* the branch outcomes as facts about the run: the accept branch ends
  with the address and the date exchanged, the quit branch without.

Screen them: the system's run with `run` (`PiDILL/Run.lean`) goes the
way the protocol says, in each branch.

## Then

* Build the typings with the explorer's tactic `pimove`
  (`PiDILL/Tactic.lean`), or as terms; close `≡` steps with the tactic
  `scong` (`PiDILL/SCTactic.lean`) or the decider `scongDecider`
  (`PiDILL/CongDecide.lean`).
* Prove the statements; pin the runs' printed processes (paste from
  Lean's output) in a test file `PiDILL/TwoBuyerTest.lean`.
* Feed the `≡` questions the protocol raises to the compiled runner
  `pidillcong` (`.lake/build/bin/pidillcong`, built by
  `lake build pidillcong`), keep its certificates, and add them to a
  generated facts file, as `SCFacts.py` does for `SCFacts.lean`
  (`PiDILL/TwoBuyerFacts.lean`, its script beside it).
* An exercise for the reader in a new file `Play/TwoBuyer.lean` (in no
  library; check with `lake env lean Play/TwoBuyer.lean`): one party's
  typing left for the reader, with its first move.

## Files

Only new files: `PiDILL/TwoBuyer*.lean`, `PiDILL/TwoBuyer*.py`,
`Play/TwoBuyer.lean`. Prefix auxiliary lemmas `tb_`. Theory files end
with `#axioms_within_file [propext, Quot.sound]`. Change no existing
file; another agent is rewriting `PiDILL/tutorial.md` and its Lean
files, and `Play/PiDILL.lean`: do not touch them.

## The rules

* No `sorry`, no `native_decide`, no new axioms.
* Build by target; once `lake build PiDILL` before you report.
* **The machine is shared.** Before each build look:
  `echo "lean $(pgrep -x lean | wc -l)"; memory_pressure | tail -1`.
  Hold back if free memory is under 30% or three or more builds are
  running. **From 23:50 tonight** another session builds the whole
  repository on a new toolchain: build only when there is room, and
  wait otherwise. Cap any exploratory evaluation: `lake env lean -M 4000`.
* Every pinned message is pasted from Lean's output.
* Commit nothing, push nothing. Report: the source files fetched; the
  rendering chosen and what it changes of the protocol; each statement
  PROVED, REFUTED or OPEN, with name and file; the axioms printed; the
  runs; what is left.
