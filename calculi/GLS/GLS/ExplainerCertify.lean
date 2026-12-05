/-
The examples of the explainer `docs/explainer/lean-certify.md`, compiled.

Every snippet the explainer shows is here, and every output it quotes is
pinned by `#guard_msgs`.  Code for the reader: it proves nothing new.
-/
import GLS.Run
import GLS.Explore
import ProofTools.Audit

namespace GLS.ExplainerCertify

open ProofTools ProofTools.Explore GLS

abbrev p : Form := .var 0
abbrev q : Form := .var 1

/-- The converse of axiom K. -/
abbrev converseK : Seq := [] ⇒ [(□p ⟶ □q) ⟶ □(p ⟶ q)]

/-! ## 1. The producer: a search, compiled, not trusted -/

/-- info: Certify.Verdict.fail (GLS.Tree.node [] [GLS.Tree.node [] [], GLS.Tree.node [0] []]) -/
#guard_msgs in
#eval glsEngine.produce converseK 0

/-! ## 2. The kernel checks its answer -/

theorem converseK_not_valid : ¬ Valid converseK :=
  noValid.verdict _ (.node [] [.node [] [], .node [0] []])

/-! ## 3. A wrong certificate is refused -/

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  noValid.check converseK (Tree.node [] [Tree.node [0] []]) = true
is false
-/
#guard_msgs in
example : ¬ Valid converseK :=
  noValid.verdict _ (.node [] [.node [0] []])

/-! ## 4. The lints -/

/-- info: R3 passes: the evaluation path of noValid is structural -/
#guard_msgs in
#certify_structural GLS.noValid

/-- info: R2 passes: the property of noValid mentions no budget -/
#guard_msgs in
#certify_statement GLS.noValid

/-! ## 5. What the theorem rests on -/

-- silent: the bound holds
#guard_msgs in
#axioms_within converseK_not_valid [propext, Quot.sound]

end GLS.ExplainerCertify
