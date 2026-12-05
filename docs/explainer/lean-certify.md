# Certified computation: LeanCertify

*Two pages on `LeanCertify`. The full procedure, with all eleven rules, is
[`SKILL.md`](../../SKILL.md); the design is [`docs/outline.md`](../outline.md);
the record of releases is [`docs/lean-certify.md`](../lean-certify.md). The
Lean below is compiled, and its outputs are pinned, in
[`calculi/GLS/GLS/ExplainerCertify.lean`](../../calculi/GLS/GLS/ExplainerCertify.lean).*

## What it is for

Some facts are best found by computation: a countermodel, a derivation from
a proof search, a bisimulation. There are two easy ways to make such a
computation a theorem, and both are poor. `native_decide` trusts Lean's
compiler and adds an axiom for it. `decide` makes the kernel run the whole
search, which is slow, and stalls where the search uses well-founded
recursion, which the kernel does not reduce.

LeanCertify splits the work. The *theory* says what holds. A *producer*,
fast and not trusted, computes a certificate. A *checker*, proved sound once,
certifies each certificate in the kernel. Only the checker runs in the
kernel, and checking an answer is usually far cheaper than finding it.

## An example: a countermodel in GL

The converse of axiom K, `(□p → □q) → □(p → q)`, is not valid in GL. The
producer for GLS is its compiled proof search, and it answers with a
countermodel:

```lean
#eval glsEngine.produce converseK 0
```

    Certify.Verdict.fail (GLS.Tree.node [] [GLS.Tree.node [] [], GLS.Tree.node [0] []])

The certificate is a finite tree: a root that sees two worlds, one where no
variable is true and one where `p` (variable 0) is true. At the root `□p`
fails (the first child), so `□p → □q` holds; and `□(p → q)` fails (the
second child, where `p` holds and `q` does not). The kernel checks this,
and only this:

```lean
theorem converseK_not_valid : ¬ Valid converseK :=
  noValid.verdict _ (.node [] [.node [] [], .node [0] []])
```

`noValid` is the certifier against validity. Its check evaluates the
sequent at the root of the tree; its soundness, proved once, says that a
tree passing the check refutes the sequent in every sense of `Valid`:

```lean
def noValid : Certify.Certifier Seq Tree (fun s => Valid s → False) where
  check s t := s.refutedM t
  sound s t h hv := not_satSeq_of_refutedAt ((Seq.refutedM_eq s t).symm.trans h)
    (hv treeModel treeModel_GL treeModel_twoValued t)
```

A wrong certificate is refused. With only the second child,

```lean
example : ¬ Valid converseK := noValid.verdict _ (.node [] [.node [0] []])
```

    error: Tactic `decide` proved that the proposition
      noValid.check converseK (Tree.node [] [Tree.node [0] []]) = true
    is false

The theorem rests on no more than Lean's two standard axioms:
`#axioms_within converseK_not_valid [propext, Quot.sound]` passes. The
search is not among them, because the theorem never mentions it.

## How it works

**A certifier is two fields.**

```lean
structure Certifier (Spec Cert : Type) (Holds : Spec → Sort u) where
  check : Spec → Cert → Bool
  sound : ∀ s c, check s c = true → Holds s
```

`K.verdict s c` is `K.sound s c h`, where the proof `h` is filled in by
`decide +kernel`: the kernel evaluates `check s c`, and nothing else.
`Holds` may be a proposition, or a type of derivations, in which case
`sound` builds the derivation from the certificate. The proof explorer of
the previous chapter is a client of this: its checkers of scripts and of
trees of moves are certifiers.

**An engine is a certifier each way, plus a producer.** `yes` certifies
`Holds s`, `no` certifies its negation, and `produce : Spec → Nat → Verdict`
returns `pass c`, `fail r`, or `flag` when its budget runs out. The budget
appears in the producer and nowhere else: a `flag` is rerun with a larger
budget and is never read as a failure. For GLS a further theorem,
`decided`, says that one of the two sides always answers.

**Lints keep the checker fit for the kernel.** Each is a command run where
the certifier is declared:

    #certify_structural GLS.noValid    -- R3 passes: the evaluation path of noValid is structural
    #certify_statement GLS.noValid     -- R2 passes: the property of noValid mentions no budget

R3 rejects, anywhere on the checker's evaluation path, what the kernel
cannot reduce: well-founded recursion, `partial` definitions,
`Classical.choice`. R2 keeps fuel out of the property. R4 (automatic on
every certifier) bounds the axioms by `[propext, Quot.sound]`, which also
rules out `native_decide`.

**Deciders** (since 0.3) combine several provers and disprovers, tried in
order or raced, with the tools named once in a settings file;
[`docs/deciders.md`](../deciders.md) explains them for a reader who does
not know Lean.

## Where next

- [`SKILL.md`](../../SKILL.md): the six steps (theory, certificate,
  checker and soundness, producer, splice, kernel check) and the rules R1
  to R11, written as a checklist.
- [`docs/outline.md`](../outline.md): the design, and why each choice was
  made.
- `calculi/GLS/GLS/Run.lean`: the GLS certifiers and engine in full;
  [lax-logic-in-lean](https://github.com/fairflow/lax-logic-in-lean)
  (`CertifyAdoption`): countermodels and derivation trees for lax logic.
