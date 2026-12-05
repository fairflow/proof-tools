# Auditing a development: `ProofTools.Audit`

*A short chapter on the audit commands. Each command is documented in the
header of its file in [`ProofTools/Audit/`](../../ProofTools/Audit/), and
[`ProofTools/Audit.lean`](../../ProofTools/Audit.lean) lists them all. The
Lean below is compiled, and its outputs are pinned, in
[`calculi/GLS/GLS/ExplainerAudit.lean`](../../calculi/GLS/GLS/ExplainerAudit.lean).*

## What it is for

A green build says that Lean accepted the proofs. It does not say that the
definitions are the ones in the paper, or which axioms the proofs use. The
audit commands answer three questions about a development: are the rules
those of the source, will they be easy to reason about, and what does each
result rest on? Each command prints its answer where it is written, and
inside `#guard_msgs` that answer becomes a test.

## Are the rules those of the paper?

An inductive family is a rule table, but it does not read like one.
`#rules` prints it as inference figures, premises over the line and side
conditions after `if`, to be read against the source line by line:

```lean
#rules GLS.Fam
```

    glr
        Fam (xbox Γ ++ [□A] ⇒ [A])
        ────────────────────────────
        Fam (Γ ⇒ Δ)
        for  A : Form
        if   □A ∈ Δ

(One of the five figures.) Premises, side conditions and data are told
apart by their types, not by their names. In the GLS campaign these figures
were checked against the Coq source rule by rule.

## Will they be easy to reason about?

`#slime` checks McBride's rule for indexed families: in the conclusion of a
constructor every index should be a variable or a constructor applied to
variables, never a function applied to something ("green slime"). A
computed index cannot be inverted by `cases`, and the statements then bend
to fit what can be.

```lean
#slime GLS.Fam
```

    GLS.Fam — 1 indices, 5 constructors, 0 carrying green slime

      clean: idP, botL, impR, impL, glr

GLS keeps its conclusions as `Γ ⇒ Δ` and puts the computation (`erase`,
`xbox`) in the premises, which is where it does no harm.

## What does each result rest on?

`#statement` prints a declaration as Lean has it, followed by its status:
OPEN if it depends on `sorry`, PROVED otherwise, with its axioms. A page
that cites a theorem shows this output instead of a hand-typed copy.

```lean
#statement GLS.completeness
```

    theorem GLS.completeness : Completeness
      where GLS.Completeness :=
        ∀ (s : Seq), Valid s → Nonempty (Fam s)
    PROVED · axioms: Quot.sound, propext

The other commands bound the axioms and show where an unwanted one comes
in. `#axioms_within d [propext, Quot.sound]` fails if `d` depends on
anything else. `#axioms_within_file` does the same for every declaration of
its file, and `#axiom_sweep` for whole libraries. Each theory file of the
calculi here ends with `#axioms_within_file [propext, Quot.sound]`, so a
use of `Classical.choice` anywhere fails the build.

When a bound fails, `#choice_path` shows how `Classical.choice` is reached,
one constant at a time, with the module of each. It often comes from the
standard library, and from places one would not suspect:

```lean
theorem twoChars : "ab".length = 2 := by decide
#choice_path twoChars
```

    'GLS.ExplainerAudit.twoChars' reaches 'Classical.choice' by:
      0. twoChars    [«this file»]
      1. String.length    [Init.Data.String.Length]
      2. String.toList    [Init.Data.String.Basic]
      ...
      9. Classical.propDecidable    [Init.Classical]
      10. Classical.choice    [Init.Prelude]

So core `String.length` reaches choice through the proofs of UTF-8
decoding. Tactics can bring it in too. `omega` given a conjunction negates
the goal and pushes the negation through `∧` classically:

```lean
theorem bothBounds (a : Nat) (h : a < 3) : a ≤ 5 ∧ a ≤ 4 := by omega
#axioms_within bothBounds [propext, Quot.sound]
```

    error: 'GLS.ExplainerAudit.bothBounds' depends on Classical.choice, which the bound does not allow.

Split first, `⟨by omega, by omega⟩`, and the same bound passes.

## Where next

- The header of each file in [`ProofTools/Audit/`](../../ProofTools/Audit/):
  `Axioms.lean` (`#axiom_path`, `#choice_path`, `#choice_sources`, the pins,
  `#cf_search`), `Rules.lean`, `Slime.lean`, `Statement.lean`,
  `FileBound.lean`, `Sweep.lean`.
- The tests, `ProofToolsTest/Audit.lean` and its neighbours, show each
  command passing and failing.
- Where the commands are used in a campaign:
  [`docs/campaign.md`](../campaign.md).
