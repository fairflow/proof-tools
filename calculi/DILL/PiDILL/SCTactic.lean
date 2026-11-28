/-
`scong`: a convenience inside a proof (G8, brief 2-3, amended 21:27).  On
a goal `P ≡ₛ Q` with `P` and `Q` closed, it runs the compiled producer
while the file is elaborated, and closes the goal with the certificate it
finds, checked by the kernel:

    scongCertifier.verdict (P, Q) c        -- by decide +kernel

So it finds and certifies at the same time.  The route of record is the
other one: the runner `pidillcong` finds, `SCFacts.py` writes the facts,
the kernel checks them later (`SCFacts.lean`).
-/
import PiDILL.SCProducer

namespace PiDILL.SCP

open Lean Elab Tactic Meta

/-- Find a certificate of `P ≡ₛ Q` with the producer and close the goal
with it, checked by the kernel. -/
syntax (name := scongTac) "scong" : tactic

@[tactic scongTac] def evalScong : Tactic := fun _ => do
  let g ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let (P, Q) ← match ty.getAppFnArgs with
    | (``PiDILL.SCong, #[P, Q]) => pure (P, Q)
    | _ => throwError "scong: the goal is not of the form P ≡ₛ Q"
  let Pv ← unsafe evalExpr Proc (mkConst ``PiDILL.Proc) P
  let Qv ← unsafe evalExpr Proc (mkConst ``PiDILL.Proc) Q
  match produce Pv Qv 8 with
  | .pass c =>
    let Ps ← Term.exprToSyntax P
    let Qs ← Term.exprToSyntax Q
    let cs ← Term.exprToSyntax (toExpr c)
    evalTactic (← `(tactic| exact (PiDILL.scongCertifier.verdict ($Ps, $Qs) $cs)))
  | .fail r => throwError "scong: not structurally congruent, the producer refutes it: {repr r}"
  | .flag => throwError "scong: flagged (a level wider than the budget, or a producer defect)"

end PiDILL.SCP
