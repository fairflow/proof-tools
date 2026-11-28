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
