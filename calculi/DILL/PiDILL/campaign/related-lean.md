# πDILL: Lean resources that already exist

Written 2026-11-28 at the reviewer's word (`decisions.md`, 17:03 GMT).
What was looked at, what was found, and what this campaign takes from
each. Nothing here was built: CSlib was read as source only, a shallow
clone in this session's scratch folder, at the reviewer's "Do NOT build
CSlib".

## CSlib (`leanprover/cslib`)

Read at commit `8b510d0` (2026-11-28), 374 Lean files. Toolchain
`leanprover/lean4:v4.37.0-rc1`; requires Mathlib; files use Lean's module
system (`module`, `public import`). Searched: every file under `Cslib/`
for "pi-calculus", "π-calculus", "session type", "linear logic",
"Sequent", "bisimil", and the folder list.

| what CSlib has | where | bearing on πDILL |
|---|---|---|
| classical linear logic, one-sided, sequents as Mathlib multisets, proofs into `Type`; η-expansion, MLL, phase semantics | `Cslib/Logics/LinearLogic/CLL/` (1636 lines) | none directly: πDILL is intuitionistic and two-zoned. **Cut elimination is not proved there**: `CutElimination.lean` holds the statements commented out, under "TODO". The Lean DILL and MALL of this repository prove it |
| CCS, named, with constants; its LTS; a behavioural theory | `Cslib/Languages/CCS/` | a model for the labelled transition system of CPT Fig. 1 if G4's route needs one |
| labelled transition systems, simulation, bisimulation, bisimilarity, trace equivalence, termination | `Cslib/Foundations/Semantics/LTS/` | the vocabulary for CPT Thm 4.2 (`≃s`) and for any behavioural equivalence, should the campaign reach them |
| notation classes for α-equivalence and substitution | `Cslib/Foundations/Syntax/` | names only; no binding theory to reuse |
| the λ-calculus, named and locally nameless | `Cslib/Languages/LambdaCalculus/` | a worked example of locally nameless binding, were the encoding changed |
| choreographies (Mech): a placeholder for upstreaming; a downstream version exists at FORM (Montesi's group) | `Cslib/Languages/Mech/` | related work: choreographies compile to processes; not session types as linear logic |

**Not found**: the π-calculus, session types, intuitionistic or dual
linear logic.

**Importing it, weighed.**

* *Against*: (1) Mathlib, a build this machine is not to make for it;
  (2) `Classical.choice` throughout (Mathlib's multisets and finiteness),
  so no theorem that touches a CSlib definition can stay within this
  package's bound `[propext, Quot.sound]`; (3) the toolchain: this
  repository is on v4.31.0, CSlib on v4.37.0-rc1, so the whole of
  `proof-tools` would have to move; (4) the module system, which the
  repository does not use; (5) nothing in it is what πDILL needs.
* *For*: shared vocabulary (`LTS`, `Bisimilarity`) with a growing
  community library; a result stated against its interfaces could later
  be offered upstream.

**Decided**: no import (`decisions.md`, 17:03 GMT). Where the campaign
needs a labelled transition system or a bisimulation, it defines one in
the shape of CSlib's `LTS` (`State`, `Label`, a transition relation), so
that a bridge later is a map, not a rewrite. One observation for the
reviewer, who alone decides on contact outside: CSlib's linear logic
lacks cut elimination, which this repository has for DILL and MALL.

## One of the reviewer's own repositories

A private repository of the reviewer's, with a π-calculus of its own,
was looked at, and its managing session was asked what carries over. It
is not public, so this file says only what the campaign takes from it:

* an earlier evaluation of CSlib there reached the decision taken here:
  no import, and a local layer in the shape of CSlib's `LTS` and
  bisimulation;
* every computed term in a rule's conclusion is an equation, never an
  index (as `#slime` enforces here, D2);
* to test whether a law of `≡` is missing, look for an invariant that
  every other law keeps;
* small substitutions checked by `rfl` before any lemma about
  substitution; printed reducts in the source checked the same way;
* one general free-name lemma, from which the lemmas for `≡` and for
  reduction are short inductions;
* for Run and Explore: a computable one-step function with two
  theorems, every listed step is a reduction and every reduction is
  listed, and a page that only shows what Lean emitted, the notation
  printed from the Lean term and never typed. Drawing a typing
  derivation would be new work.
