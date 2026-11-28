# πDILL: notes on the method

Where the skill `calculus-campaign` was wrong, silent or unclear, and
what was done. Each note proposes a change; the directing session
decides.

1. **An extension of a calculus already adopted** (2026-11-28). The
   skill says "an extension is a campaign of its own" and puts every
   campaign at `calculi/<Calculus>/`, a package of its own. πDILL is
   DILL with processes attached, and reuses DILL's family and theorems;
   a package of its own would depend on another package under
   `calculi/`, which no campaign has done. Done: a second library of the
   DILL package, `calculi/DILL/PiDILL/`. Proposed: say in the first act
   that a calculus built on one already adopted may live in that
   calculus's package, and how its campaign folder is named.
2. **Tacit conventions of the source** (2026-11-28). The skill's rule
   table has kinds of divergence, but nothing on the conventions a
   paper states once in prose and never in a rule ("we tacitly assume
   that all channels … are distinct", Barendregt's convention, typing
   modulo `≡`). Done: each made a side condition or a rule, and entered
   as a decision and a divergence. Proposed: a line in
   `reference/adopt.md` §3 on tacit conventions: find them in Q1, and
   decide for each whether it is a side condition of every rule, a rule
   of its own, or a hypothesis of every theorem.
3. **Times written from estimate** (2026-11-28). The operator wrote
   four times into the records from its own sense of elapsed time
   (16:40, 16:45, 16:50), all late by 10 to 20 minutes; a reading of
   the clock at 16:37 showed it, and they were corrected from the
   commits' times. The skill says "times from the clock" for the cost
   log only. Proposed: say it of every time in every record, and that a
   time not read from the clock is written as a bound from the nearest
   reading or commit.
4. **A proof term with `And` matched in data** (2026-11-28, from the
   agent of brief 2-1). A construction on `Typ` that matched on an `And`
   proof coming from a tactic computed in the interpreter and was stuck
   in the kernel (an `And.rec` it could not reduce); projections (`h.1`,
   `h.2`) fixed it. Proposed: a line in `reference/certify.md` beside the
   note on well-founded recursion: a function the kernel must run takes
   the parts of a conjunction by projection, not by pattern matching.
5. **Existing Lean libraries, before every campaign** (2026-11-28, the
   reviewer's word, `decisions.md` 17:03). The skill's Q5 asks whether
   the calculus "has been formalised already, in any prover", and the
   survey searched papers; it did not look in CSlib, nor in the
   reviewer's own repositories. Proposed: Q5
   names CSlib (`leanprover/cslib`) and the reviewer's repositories as
   places to look every time, read as source (never built: it needs
   Mathlib), with a table of what each has, and a decision on importing
   weighed against the axiom policy and the toolchain.

## 6. A notation that is already Lean's (2026-11-28, from the explorer's agent)

`Proc.lean` declares `∣` (U+2223) for parallel composition; it is also
core Lean's "divides". `P ∣ Q ∣ R` then fails to elaborate: Lean looks
for a `Dvd` instance on `Proc`. Written `.par` in the tests; the
exercises file warns of it. **For the skill**: before declaring a
calculus's notation, check that the symbol is not already a notation of
core Lean (`#check (· ∣ ·)`); prefer one that is not, or scope it under
a namespace that is opened only where it is meant.

## 7. Two agents, one namespace (2026-11-28)

The agents of briefs 1-5 and 2-2 each declared `PiDILL.rename_self`
in files neither imported from the other; a module importing both
would have failed, and building by target hid it. The agent of 2-2
found it and renamed its own. **For the skill**: when two agents write
in one namespace at once, tell each a prefix for its auxiliary lemmas,
and build the whole library together before recording either.

## 8. A certificate is not always quicker to check than the decider is to run (2026-11-28, G8)

For `≡ₛ`, the kernel checked a found certificate (`SCc`, a proof of
`≡` step by step, each step carrying whole processes) 1 to 7 times more
slowly than it ran the proved decider on the same pair. The certificate
format, not the split, is the cause: a format that names only the
matching (the permutation of binders and threads, level by level) would
be checked against the normal forms in one pass. **For the skill**
(`reference/certify.md`, where the two times are described): before
choosing the route to the kernel, measure the kernel's check of a
certificate against the kernel's run of a proved decider where one
exists; the gain of a certificate is in proportion to the cost of the
search it removes, and it can be negative.

## 9. Statements first, when an agent writes them (2026-11-28, G9)

Three times today in this campaign an agent's named statements reached
`main` in the same commit as their proofs (the directing session's
count, at 15d6ad0): the brief described the statements in prose and
asked for them "before any proof", but the agent wrote both and
reported once. **For the skill** (`templates/brief.md`): a brief that
leaves the statements to the agent says, in so many words, "write the
named statements, build them and report them; then prove them", and the
operator commits the statements on their own before the proofs.
