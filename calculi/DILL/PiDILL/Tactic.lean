/-
The editor's part of the πDILL instance: how a judgment and a move are
written, the moves to try, and the tactic `pimove`.

A judgment is shown in the source's notation, `Γ; Δ ⊢ P :: z:C`.  Names are
numbers in Lean; they are shown as the letters `a` to `z` (0 to 25), then
`n26`, `n27`, ….  The lines the tactic suggests write a name by its letter
too: a file that clicks them opens `PiDILL.Letters`, where the letters are
declared.

Code, not theory: nothing here is trusted, and the file carries no bound
on axioms.
-/
import PiDILL.Move

namespace PiDILL

open ProofTools ProofTools.Explore DILL

/-! The names as letters, for the lines the tactic suggests. -/
namespace Letters
abbrev a : Name := 0
abbrev b : Name := 1
abbrev c : Name := 2
abbrev d : Name := 3
abbrev e : Name := 4
abbrev f : Name := 5
abbrev g : Name := 6
abbrev h : Name := 7
abbrev i : Name := 8
abbrev j : Name := 9
abbrev k : Name := 10
abbrev l : Name := 11
abbrev m : Name := 12
abbrev n : Name := 13
abbrev o : Name := 14
abbrev p : Name := 15
abbrev q : Name := 16
abbrev r : Name := 17
abbrev s : Name := 18
abbrev t : Name := 19
abbrev u : Name := 20
abbrev v : Name := 21
abbrev w : Name := 22
abbrev x : Name := 23
abbrev y : Name := 24
abbrev z : Name := 25
end Letters

/-! ## Text -/

/-- A name as text: a letter for 0 to 25, `n26`, … after. -/
def nameStr (n : Name) : String :=
  if n < 26 then (Char.ofNat ('a'.toNat + n)).toString else "n" ++ toString n

/-- A formula as text, in the source's notation.  A formula with a binary
connective inside another is in parentheses; `!` binds closest.  An atom
(no rule of πDILL has one) is `X0`, `X1`, …. -/
def formStr : Form → Bool → String
  | .atom n, _ => "X" ++ toString n
  | .one, _ => "1"
  | .top, _ => "⊤"
  | .zero, _ => "0"
  | .tensor A B, inner => let s := formStr A true ++ " ⊗ " ++ formStr B true
      if inner then "(" ++ s ++ ")" else s
  | .lolli A B, inner => let s := formStr A true ++ " ⊸ " ++ formStr B true
      if inner then "(" ++ s ++ ")" else s
  | .wth A B, inner => let s := formStr A true ++ " & " ++ formStr B true
      if inner then "(" ++ s ++ ")" else s
  | .plus A B, inner => let s := formStr A true ++ " ⊕ " ++ formStr B true
      if inner then "(" ++ s ++ ")" else s
  | .bang A, _ => "!" ++ formStr A true

/-- A process as text, in the source's notation.  `par` says whether a
parallel composition here is to be put in parentheses: under a prefix and
on the right of `∣`. -/
def procStr : Proc → Bool → String
  | .nil, _ => "0"
  | .par P Q, par => let s := procStr P false ++ " ∣ " ++ procStr Q true
      if par then "(" ++ s ++ ")" else s
  | .nu y P, _ => "(ν" ++ nameStr y ++ ")" ++ procStr P true
  | .out x y P, _ => nameStr x ++ "⟨" ++ nameStr y ++ "⟩." ++ procStr P true
  | .inp x y P, _ => nameStr x ++ "(" ++ nameStr y ++ ")." ++ procStr P true
  | .rep x y P, _ => "!" ++ nameStr x ++ "(" ++ nameStr y ++ ")." ++ procStr P true
  | .inl x P, _ => nameStr x ++ ".inl; " ++ procStr P true
  | .inr x P, _ => nameStr x ++ ".inr; " ++ procStr P true
  | .case x P Q, _ => nameStr x ++ ".case(" ++ procStr P false ++ ", " ++ procStr Q false ++ ")"

/-- A hypothesis as text: `x:A`. -/
def hypStr (h : Hyp) : String := nameStr h.1 ++ ":" ++ formStr h.2 false

/-- A zone as text: its hypotheses with commas, `·` where it is empty. -/
def zoneStr (Γ : List Hyp) : String :=
  if Γ.isEmpty then "·" else ", ".intercalate (Γ.map hypStr)

/-- A judgment as text: `Γ; Δ ⊢ P :: z:C`, as the source writes it. -/
def judgStr (j : PJ) : String :=
  zoneStr j.unr ++ "; " ++ zoneStr j.lin ++ " ⊢ " ++ procStr j.proc false ++ " :: " ++
    nameStr j.chan ++ ":" ++ formStr j.goal false

/-- A list of hypotheses as text, in brackets. -/
def hypsStr (Γ : List Hyp) : String := "[" ++ ", ".intercalate (Γ.map hypStr) ++ "]"

/-- A move as text: the source's name of the rule, its hypothesis or
type, and for the rules that divide the linear zone, the part that goes to
the first premise. -/
def moveStr : Move → String
  | .oneL x => "T1L " ++ hypStr (x, 𝟏)
  | .oneR => "T1R"
  | .tensorL x A B => "T⊗L " ++ hypStr (x, A ⊗ B)
  | .tensorR A B Δ => "T⊗R " ++ formStr (A ⊗ B) false ++ " " ++ hypsStr Δ
  | .lolliL x A B Δ => "T⊸L " ++ hypStr (x, A ⊸ B) ++ " " ++ hypsStr Δ
  | .lolliR A B => "T⊸R " ++ formStr (A ⊸ B) false
  | .cut A Δ => "Tcut " ++ formStr A true ++ " " ++ hypsStr Δ
  | .cutU A => "Tcut! " ++ formStr A true
  | .copy A => "Tcopy " ++ formStr A true
  | .bangL x u A => "T!L " ++ hypStr (x, !A) ++ " to " ++ nameStr u
  | .bangR A => "T!R " ++ formStr (!A) false
  | .plusL x A B => "T⊕L " ++ hypStr (x, A ⊕ B)
  | .withL₂ x A B => "T&L2 " ++ hypStr (x, A & B)
  | .withR A B => "T&R " ++ formStr (A & B) false
  | .withL₁ x A B => "T&L1 " ++ hypStr (x, A & B)
  | .plusR₁ A B => "T⊕R1 " ++ formStr (A ⊕ B) false
  | .plusR₂ A B => "T⊕R2 " ++ formStr (A ⊕ B) false
  | .equiv Q _ => "≡ from " ++ procStr Q false

/-! ## Lean source, for the lines the tactic suggests -/

/-- A name as Lean source: its letter (declared in `PiDILL.Letters`), or
its number. -/
def nameSrc (n : Name) : String := if n < 26 then nameStr n else toString n

/-- A formula as Lean source, with the notations of `DILL.Form`.  `!A`
inside anything is `(!A)`: core Lean's `!` would otherwise take what
follows. -/
def formSrc : Form → Bool → String
  | .atom n, _ => s!"(Form.atom {n})"
  | .one, _ => "𝟏"
  | .top, _ => "⊤"
  | .zero, _ => "𝟎"
  | .tensor A B, inner => let s := formSrc A true ++ " ⊗ " ++ formSrc B true
      if inner then "(" ++ s ++ ")" else s
  | .lolli A B, inner => let s := formSrc A true ++ " ⊸ " ++ formSrc B true
      if inner then "(" ++ s ++ ")" else s
  | .wth A B, inner => let s := formSrc A true ++ " & " ++ formSrc B true
      if inner then "(" ++ s ++ ")" else s
  | .plus A B, inner => let s := formSrc A true ++ " ⊕ " ++ formSrc B true
      if inner then "(" ++ s ++ ")" else s
  | .bang A, inner => if inner then "(!" ++ formSrc A true ++ ")" else "!" ++ formSrc A true

/-- A list of hypotheses, in Lean source. -/
def hypsSrc (Γ : List Hyp) : String :=
  "[" ++ ", ".intercalate (Γ.map fun h => "(" ++ nameSrc h.1 ++ ", " ++ formSrc h.2 false ++ ")")
    ++ "]"

/-- A process as Lean source, its constructors in full. -/
def procSrc : Proc → String
  | .nil => "Proc.nil"
  | .par P Q => s!"(Proc.par {procSrc P} {procSrc Q})"
  | .nu y P => s!"(Proc.nu {nameSrc y} {procSrc P})"
  | .out x y P => s!"(Proc.out {nameSrc x} {nameSrc y} {procSrc P})"
  | .inp x y P => s!"(Proc.inp {nameSrc x} {nameSrc y} {procSrc P})"
  | .rep x y P => s!"(Proc.rep {nameSrc x} {nameSrc y} {procSrc P})"
  | .inl x P => s!"(Proc.inl {nameSrc x} {procSrc P})"
  | .inr x P => s!"(Proc.inr {nameSrc x} {procSrc P})"
  | .case x P Q => s!"(Proc.case {nameSrc x} {procSrc P} {procSrc Q})"

/-- A certificate as Lean source, its constructors in full. -/
def sccSrc : SCc → String
  | .par_nil P => s!"(SCc.par_nil {procSrc P})"
  | .par_comm P Q => s!"(SCc.par_comm {procSrc P} {procSrc Q})"
  | .par_assoc P Q R => s!"(SCc.par_assoc {procSrc P} {procSrc Q} {procSrc R})"
  | .nu_nil x => s!"(SCc.nu_nil {nameSrc x})"
  | .nu_par x P Q => s!"(SCc.nu_par {nameSrc x} {procSrc P} {procSrc Q})"
  | .nu_nu x y P => s!"(SCc.nu_nu {nameSrc x} {nameSrc y} {procSrc P})"
  | .nu_rn y y' P => s!"(SCc.nu_rn {nameSrc y} {nameSrc y'} {procSrc P})"
  | .inp_rn x y y' P => s!"(SCc.inp_rn {nameSrc x} {nameSrc y} {nameSrc y'} {procSrc P})"
  | .rep_rn x y y' P => s!"(SCc.rep_rn {nameSrc x} {nameSrc y} {nameSrc y'} {procSrc P})"
  | .refl P => s!"(SCc.refl {procSrc P})"
  | .symm c => s!"(SCc.symm {sccSrc c})"
  | .trans c d => s!"(SCc.trans {sccSrc c} {sccSrc d})"
  | .par c d => s!"(SCc.par {sccSrc c} {sccSrc d})"
  | .nu y c => s!"(SCc.nu {nameSrc y} {sccSrc c})"
  | .out x y c => s!"(SCc.out {nameSrc x} {nameSrc y} {sccSrc c})"
  | .inp x y c => s!"(SCc.inp {nameSrc x} {nameSrc y} {sccSrc c})"
  | .rep x y c => s!"(SCc.rep {nameSrc x} {nameSrc y} {sccSrc c})"
  | .inl x c => s!"(SCc.inl {nameSrc x} {sccSrc c})"
  | .inr x c => s!"(SCc.inr {nameSrc x} {sccSrc c})"
  | .case x c d => s!"(SCc.case {nameSrc x} {sccSrc c} {sccSrc d})"

/-- A move as it is typed after the tactic's name. -/
def moveSrc : Move → String
  | .oneL x => s!"oneL {nameSrc x}"
  | .oneR => "oneR"
  | .tensorL x A B => s!"tensorL {nameSrc x} {formSrc A true} {formSrc B true}"
  | .tensorR A B Δ => s!"tensorR {formSrc A true} {formSrc B true} {hypsSrc Δ}"
  | .lolliL x A B Δ => s!"lolliL {nameSrc x} {formSrc A true} {formSrc B true} {hypsSrc Δ}"
  | .lolliR A B => s!"lolliR {formSrc A true} {formSrc B true}"
  | .cut A Δ => s!"cut {formSrc A true} {hypsSrc Δ}"
  | .cutU A => s!"cutU {formSrc A true}"
  | .copy A => s!"copy {formSrc A true}"
  | .bangL x u A => s!"bangL {nameSrc x} {nameSrc u} {formSrc A true}"
  | .bangR A => s!"bangR {formSrc A true}"
  | .plusL x A B => s!"plusL {nameSrc x} {formSrc A true} {formSrc B true}"
  | .withL₂ x A B => s!"withL₂ {nameSrc x} {formSrc A true} {formSrc B true}"
  | .withR A B => s!"withR {formSrc A true} {formSrc B true}"
  | .withL₁ x A B => s!"withL₁ {nameSrc x} {formSrc A true} {formSrc B true}"
  | .plusR₁ A B => s!"plusR₁ {formSrc A true} {formSrc B true}"
  | .plusR₂ A B => s!"plusR₂ {formSrc A true} {formSrc B true}"
  | .equiv Q c => s!"equiv {procSrc Q} {sccSrc c}"

/-! ## The moves to try -/

/-- The sublists of a list: every way to keep some of its members, in
order. -/
def sublists : List Hyp → List (List Hyp)
  | [] => [[]]
  | h :: Γ => let r := sublists Γ; r ++ r.map (h :: ·)

/-- The divisions of a zone between the two parts `P` and `Q` of a
process that the free names allow: a hypothesis whose name is free in `P`
goes to the first part, one free in `Q` to the second, one free in neither
(a name of type `1`) to either. -/
def divisions (lin : List Hyp) (P Q : Proc) : List (List Hyp) :=
  (sublists lin).eraseDups.filter fun Δ =>
    Δ.all (fun h => !(Q.fn.contains h.1)) && lin.all (fun h => !(P.fn.contains h.1) || Δ.contains h)

/-- **The certificates of `≡` proposed** (none is trusted; each is checked
when the move is made), for the gaps between a process as the source
writes it and as the rules build it:

* `(νy)x⟨y⟩.P`, the sent name provided by `0`: from `(νy)x⟨y⟩.(0 ∣ P)`
  (not where `x` is unrestricted: Tcopy wants `(νy)x⟨y⟩.P` as it is);
* `(νx)(P ∣ Q)` with the provider of `x` on the right: from
  `(νx)(Q ∣ P)`;
* `P ∣ (νx)Q`, `x` not free in `P`: from `(νx)(P ∣ Q)`. -/
def equivCands (unr : List Hyp) : Proc → List Move
  | .nu y (.out x y' P) =>
      if y = y' && !(unr.map (·.1)).contains x then
        match P with
        | .par _ _ => []
        | _ => [Move.equiv (.nu y (.out x y (.par .nil P)))
                  (.nu y (.out x y (.trans (.par_comm .nil P) (.par_nil P))))]
      else []
  | .nu x (.par P Q) => [Move.equiv (.nu x (.par Q P)) (.nu x (.par_comm Q P))]
  | .par P (.nu x Q) =>
      if P.fn.contains x then [] else [Move.equiv (.nu x (.par P Q)) (.symm (.nu_par x P Q))]
  | _ => []

/-- **The moves to try at a judgment**, the rules that lose nothing first:
T1R; T1L at each `x:1`; T⊸R and T&R; T⊗L, T⊕L and T!L (keeping the name)
at each linear hypothesis; then the choices: T⊕R1, T⊕R2, T!R, and T⊗R at
each division the free names allow; T&L1, T&L2, and T⊸L at each division;
a copy of each unrestricted hypothesis; last, the certificates of `≡` of
`equivCands`.  No cut is proposed: its type is not in the judgment.  More
than can apply; those that do not are dropped by the library. -/
def candidates (j : PJ) : List Move :=
  let lin := j.lin.eraseDups
  let P₁ := j.proc.cont.cont.cont
  let Q₁ := j.proc.cont.cont.cont₂
  [Move.oneR] ++
  (lin.filterMap fun h => if h.2 = 𝟏 then some (Move.oneL h.1) else none) ++
  (match j.goal with
    | .lolli A B => [Move.lolliR A B]
    | .wth A B => [Move.withR A B]
    | _ => []) ++
  (lin.flatMap fun h =>
    match h.2 with
    | .tensor A B => [Move.tensorL h.1 A B]
    | .plus A B => [Move.plusL h.1 A B]
    | .bang A => [Move.bangL h.1 h.1 A]
    | _ => []) ++
  (match j.goal with
    | .plus A B => [Move.plusR₁ A B, Move.plusR₂ A B]
    | .bang A => [Move.bangR A]
    | .tensor A B => (divisions j.lin P₁ Q₁).map fun Δ => Move.tensorR A B Δ
    | _ => []) ++
  (lin.flatMap fun h =>
    match h.2 with
    | .wth A B => [Move.withL₁ h.1 A B, Move.withL₂ h.1 A B]
    | .lolli A B =>
        (divisions (Zone.erase j.lin h) P₁ Q₁).map fun Δ => Move.lolliL h.1 A B Δ
    | _ => []) ++
  (j.unr.eraseDups.map fun h => Move.copy h.2) ++
  equivCands j.unr j.proc

instance : Explorable S where
  candidates := candidates
  showJudg := judgStr
  showMove := moveStr
  quoteJudg := inferInstanceAs (Lean.ToExpr PJ)
  quoteMove := inferInstanceAs (Lean.ToExpr Move)
  moveSource m := some (moveSrc m)

-- `pimove` is `apply_move`, fixed to πDILL.
declare_move_tactic pimove for S

end PiDILL
