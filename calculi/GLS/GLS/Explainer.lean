/-
The examples of the explainer `docs/explainer/proof-explorer.md`, compiled.

Every snippet the explainer shows is in this file, and every output it
quotes is pinned here by `#guard_msgs`: a change to the library that changes
what the reader would see breaks this build.  Code for the reader: it proves
nothing new, and has no bound on axioms.
-/
import GLS.Explore

namespace GLS.Explainer

open ProofTools ProofTools.Explore GLS

abbrev p : Form := .var 0
abbrev q : Form := .var 1

/-! ## 1. Asking what applies -/

/--
info: glsmove: at goal 0, 1 move applies; no move is made. Try these:
  [apply] glsmove impR □(□p ⟶ p) □p
-/
#guard_msgs in
example : Att S true ([] ⇒ [□(□p ⟶ p) ⟶ □p]) := by
  glsmove
  all_goals leave_open

/-! ## 2. Building Löb's axiom -/

def lob : Der S ([] ⇒ [□(□p ⟶ p) ⟶ □p]) := by
  glsmove impR □(□p ⟶ p) □p
  glsmove glr p
  glsmove impL □p p
  glsmove glr p
  glsmove idP 0
  glsmove idP 0

/-! ## 3. A move that does not apply -/

/-- error: the move does not apply to goal 0: GLR: the boxed formula is not in the succedent -/
#guard_msgs in
example : Att S true ([] ⇒ [□p ⟶ p]) := by
  glsmove impR □p p
  glsmove glr p

/-! ## 4. Walking the tree -/

/--
info: > ⇒ □(□p → p) → □p   by ImpR □(□p → p) → □p
    0: □(□p → p) ⇒ □p   by GLR □p   [closed]
  at the root: 1 premise; no open goals
---
info: Motions from here:
  [apply] down 0
-/
#guard_msgs in
#walk lob

/--
info:   ⇒ □(□p → p) → □p   by ImpR □(□p → p) → □p
    □(□p → p) ⇒ □p   by GLR □p
>     □p → p, □(□p → p), □p ⇒ p   by ImpL □p → p
        0: □(□p → p), □p ⇒ □p, p   by GLR □p   [closed]
        1: p, □(□p → p), □p ⇒ p   by IdP p   [closed]
  at 0.0: 2 premises; no open goals
---
info: Motions from here:
  [apply] down 0
  [apply] down 1
  [apply] up
  [apply] top
-/
#guard_msgs in
#walk lob down 0 down 0

/-! ## 5. Where there is no derivation -/

/-- error: glsmove: no move applies at goal 0 -/
#guard_msgs in
example : Att S true ([] ⇒ [□p ⟶ p]) := by
  glsmove impR □p p
  glsmove

/--
info: ⇒ □p → p
  is not derivable in GLS: it is false at the root of
{}
-/
#guard_msgs in
#eval IO.println (explain ([] ⇒ [□p ⟶ p]))

/-- The same, as a theorem: the kernel checks the one-world countermodel. -/
example : ¬ Derivable ([] ⇒ [□p ⟶ p]) := noDerivable.verdict _ (.node [] [])

/-! ## 6. Out to the calculus of the paper -/

/-- `famOfDer lob` is the derivation built above, as a derivation of `Fam`,
the family that states GLS as its source does.  So Löb's axiom is valid:
true at every world of every two-valued model of GL (a transitive relation
whose converse is well-founded). -/
example : Valid ([] ⇒ [□(□p ⟶ p) ⟶ □p]) := soundness _ (famOfDer lob)

end GLS.Explainer
