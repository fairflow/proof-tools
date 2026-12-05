# The proof explorer

*Two pages on `ProofTools.Explore`. The full reference is
[`docs/explore.md`](../explore.md); installing is
[`docs/install.md`](../install.md). The Lean below is compiled, and its
outputs are pinned, in
[`calculi/GLS/GLS/Explainer.lean`](../../calculi/GLS/GLS/Explainer.lean).*

## What it is for

You have a proof calculus from a paper and want to try it: build
derivations a rule at a time, be told when a rule does not apply and why,
and have every finished derivation checked by Lean's kernel. The explorer
does this for any calculus. You state three things about the calculus and
prove one; the library supplies the rest.

## An example: Löb's axiom in GLS

GLS is a sequent calculus for the provability logic GL (Goré, Ramanayake
and Shillito, TABLEAUX 2021). Its five rules are *moves* named by their
principal formula: `idP n`, `botL`, `impR A B`, `impL A B` and `glr A`.
The tactic `glsmove` makes one move; on its own it lists the moves that
apply, and a click on **[apply]** writes one into the file. Löb's axiom
takes six moves:

```lean
def lob : Der S ([] ⇒ [□(□p ⟶ p) ⟶ □p]) := by
  glsmove impR □(□p ⟶ p) □p   -- leaves  □(□p → p) ⇒ □p
  glsmove glr p                -- leaves  □p → p, □(□p → p), □p ⇒ p
  glsmove impL □p p            -- two goals
  glsmove glr p
  glsmove idP 0
  glsmove idP 0
```

A move that does not apply is refused, with the reason. At `□p ⇒ p`,
`glsmove glr p` gives

    error: the move does not apply to goal 0: GLR: the boxed formula is not in the succedent

`#walk lob down 0 down 0` draws the finished tree two steps below the
root, with `>` at the focus, and offers the motions that can be made from
there; a click appends the motion to the line:

      ⇒ □(□p → p) → □p   by ImpR □(□p → p) → □p
        □(□p → p) ⇒ □p   by GLR □p
    >     □p → p, □(□p → p), □p ⇒ p   by ImpL □p → p
            0: □(□p → p), □p ⇒ □p, p   by GLR □p   [closed]
            1: p, □(□p → p), □p ⇒ p   by IdP p   [closed]

Where there is no derivation, the search for GLS says why. For `⇒ □p → p`
it returns a countermodel of one world that sees nothing (so `□p` holds
there and `p` does not), and the kernel checks it as a theorem:

```lean
example : ¬ Derivable ([] ⇒ [□p ⟶ p]) := noDerivable.verdict _ (.node [] [])
```

Finally, `famOfDer lob` is the same derivation in GLS as its source
states it (an inductive family `Fam`), so the soundness theorem applies:

```lean
example : Valid ([] ⇒ [□(□p ⟶ p) ⟶ □p]) := soundness _ (famOfDer lob)
```

## How it works

**Three things to state.** A calculus is given as

```lean
structure ProofSystem where
  Judg : Type                                       -- what is derived
  Move : Type                                       -- a rule, named by its data
  step : Move → Judg → Except String (List Judg)    -- the premises, or why the move does not apply
```

For GLS, `Judg` is sequents, `Move` has a constructor per rule, and `step`
gives each rule's side condition, premises and refusal message.

**One thing to prove.** Each move that applies is a rule of the paper's
calculus `T`:

    S.SoundT T  :=  ∀ m j ps, S.step m j = .ok ps → Each T ps → T j

From that the library gives `Der.mapOut : S.SoundT T → Der S j → T j`,
which is how `famOfDer` above carries a derivation to the paper's family.

**Derivations are data, and the kernel checks them.** Each node of a
derivation records its move, its premises, and the equation
`S.step m j = .ok ps`, which the kernel proves by evaluating `step`. So the
tactic, the search and the drawing need not be trusted: whatever they
build is accepted only if the kernel computes the same premises. A
derivation also has a *script*, the list of its moves, which can be
stored, replayed and checked; a search procedure only has to produce one.

**The walk moves a zipper.** `#walk` holds the focus and the path back to
the root (Huet's zipper), so each motion is one local step. The zipper is
written once, for any indexed family of trees, with its laws proved.

**The same in every calculus.** GLS, MALL, DILL and Brünnler's nested
sequents for K are instances in this repository. Each has its own alias of
`apply_move` (`mallmove`, …), and `#walk` works the same in each.

## Where next

- [`calculi/GLS/Play/GLSTutorial.lean`](../../calculi/GLS/Play/GLSTutorial.lean):
  this example at length, in the editor; the other calculi have tutorials
  in their `Play/` folders.
- [`docs/explore.md`](../explore.md): the reference, including how to
  declare an instance for your own calculus.
- [`docs/campaign.md`](../campaign.md): how a calculus is brought from the
  paper to this point.
