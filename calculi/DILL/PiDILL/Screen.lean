/-
Screens of the statements: instances that show a hypothesis is needed.
Theory file: it ends with its bound on axioms.
-/
import PiDILL.Statements

namespace PiDILL

open Proc

/-- `x⟨a⟩.0 ∣ !x(z).x⟨z⟩.0`, with `x = 0`, `a = 1`, `z = 2`: a replicated
server that calls itself.  It is not typable, by hand and not in Lean (T!R provides `x`, so its
body cannot use `x`), and it reduces to itself up to `≡`. -/
def selfServer : Proc := .out 0 1 .nil ∣ .rep 0 2 (.out 0 2 .nil)

theorem selfServer_red : selfServer ⟶ selfServer :=
  .cong (.refl _) (.repl 0 1 2 _ _ (by decide))
    (.trans (.par_comm _ _) (.par_nil _))

/-- **G7 needs its hypothesis of typing**: without it, a process starts
an infinite sequence of reductions. -/
theorem untyped_loop : ∃ f : Nat → Proc, f 0 = selfServer ∧ ∀ n, f n ⟶ f (n + 1) :=
  ⟨fun _ => selfServer, rfl, fun _ => selfServer_red⟩

end PiDILL

#axioms_within_file [propext, Quot.sound]
