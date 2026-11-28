/-
Tests of `PiDILL/Run.lean` on the source's systems: the runs, printed in
the source's notation, and checked by the kernel.  Code and tests: no
bound on axioms.
-/
import PiDILL.Run
import PiDILL.Source

namespace PiDILL.RunTest

open DILL Proc PiDILL.Source

/-- The names of `Source.lean`, as the source writes them. -/
def nameText (n : Name) : String :=
  match ["s", "tea", "cc", "r", "pn", "cn", "rc", "c", "pr", "−", "cof"][n]? with
  | some t => t
  | none => s!"n{n}"

/-- A process in the source's notation. -/
def procText : Proc → String
  | .nil => "0"
  | .par P Q => s!"({(procText P)} ∣ {(procText Q)})"
  | .nu y P => s!"(ν{nameText y}){(procText P)}"
  | .out x y P => s!"{nameText x}⟨{nameText y}⟩.{(procText P)}"
  | .inp x y P => s!"{nameText x}({nameText y}).{(procText P)}"
  | .rep x y P => s!"!{nameText x}({nameText y}).{(procText P)}"
  | .inl x P => s!"{nameText x}.inl; {(procText P)}"
  | .inr x P => s!"{nameText x}.inr; {(procText P)}"
  | .case x P Q => s!"{nameText x}.case({(procText P)}, {(procText Q)})"

/-- The closed system of CPT p. 9. -/
def sys : Proc := .nu s (SrvBody ∣ BClntBody)

/-- The replicated server with one client (CPT p. 13, one client). -/
def shared : Proc := .nu c (Server ∣ BClient)

/-! ## The system of p. 9: three communications, then no reduct -/

/--
info: (νs)(s(pn).s(cn).(νrc)s⟨rc⟩.0 ∣ (νtea)s⟨tea⟩.(νcc)s⟨cc⟩.s(r).0)
(νs)(νtea)((νcc)s⟨cc⟩.s(r).0 ∣ (s(cn).(νrc)s⟨rc⟩.0 ∣ 0))
(νs)(νtea)(νcc)(s(r).0 ∣ ((νrc)s⟨rc⟩.0 ∣ 0))
(νs)(νtea)(νcc)(νrc)(0 ∣ (0 ∣ 0))
-/
#guard_msgs in
#eval IO.println ("\n".intercalate ((run 10 sys).map procText))

/-- The kernel computes the run: four processes, the last with no reduct. -/
theorem sys_run_length : (run 10 sys).length = 4 := by decide +kernel

theorem sys_run_end : reducts (nus [s, tea, cc, rc] (.nil ∣ (.nil ∣ .nil))) = [] := by
  decide +kernel

/-- One reduct of the system, and the reduction it is. -/
theorem sys_first_step :
    sys ⟶ .nu s (.nu tea (.nu cc (.out s cc (.inp s r .nil)) ∣
      (.inp s cn (.nu rc (.out s rc .nil)) ∣ .nil))) :=
  reducts_sound (by decide +kernel)

/-! ## The replicated server with one client -/

/-! R! makes a copy of the server for the client; the session then runs
as on p. 9, and what is left is the replicated server, which has no
reduct: the process is not live (CPT Thm 4.5, "a composition of
replicated servers"). -/

/--
info: (νc)(!c(s).s(pn).s(cn).(νrc)s⟨rc⟩.0 ∣ (νs)c⟨s⟩.(νtea)s⟨tea⟩.(νcc)s⟨cc⟩.s(r).0)
(νc)(νs)((νtea)s⟨tea⟩.(νcc)s⟨cc⟩.s(r).0 ∣ (s(pn).s(cn).(νrc)s⟨rc⟩.0 ∣ (!c(s).s(pn).s(cn).(νrc)s⟨rc⟩.0 ∣ 0)))
(νc)(νs)(νtea)((νcc)s⟨cc⟩.s(r).0 ∣ (s(cn).(νrc)s⟨rc⟩.0 ∣ (!c(s).s(pn).s(cn).(νrc)s⟨rc⟩.0 ∣ 0)))
(νc)(νs)(νtea)(νcc)(s(r).0 ∣ ((νrc)s⟨rc⟩.0 ∣ (!c(s).s(pn).s(cn).(νrc)s⟨rc⟩.0 ∣ 0)))
(νc)(νs)(νtea)(νcc)(νrc)(0 ∣ (0 ∣ (!c(s).s(pn).s(cn).(νrc)s⟨rc⟩.0 ∣ 0)))
-/
#guard_msgs in
#eval IO.println ("\n".intercalate ((run 10 shared).map procText))

/-- Four reductions, then none. -/
theorem shared_run_length : (run 10 shared).length = 5 := by decide +kernel

theorem shared_run_end : ((run 10 shared).getLast?.map reducts) = some [] := by decide +kernel

end PiDILL.RunTest
