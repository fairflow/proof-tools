/-
The producer of G8 (brief 2-3, amended): untrusted, compiled, unproved.
It answers a question `(P, Q)` with a certificate `SCc` of `P ≡ₛ Q`
(checked by `scongCertifier`), a reason `SCr` against it (checked by
`scongRefuter`), or a flag.

How a certificate is found, each step written as `SCc` steps:

1. `canon`: every bound name renamed (Sα: `nu_rn`, `inp_rn`, `rep_rn`) to
   a fresh name of its own, `P`'s from one counter and `Q`'s after them.
2. `norm`: the normal form `(νn⃗)(G₁ ∣ … ∣ Gₖ ∣ 0)` at each level:
   restrictions pulled out (Sν∣, S∣C), parallel compositions flattened
   (S∣A), `0` dropped (S0), an unused restriction dropped through
   `P ≡ P ∣ 0 ≡ P ∣ (νx)0 ≡ (νx)(P ∣ 0) ≡ (νx)P` (S0, Sν0, Sν∣), after it
   is moved inward (Sνν).
3. `mlevel`: a matching of the two normal forms, a bijection of the bound
   names of `Q` onto those of `P`, every permutation of a level's binders
   and every pairing of its threads tried.
4. `alphaRen`: `Q`'s bound names renamed by the matching (Sα).
5. `levelCert`: the binders put in `P`'s order (Sνν, adjacent
   exchanges) and the threads in `P`'s order (S∣C, S∣A), at every level.

The certificate is `P ≡ NF(P) ≡ NF(Q) ≡ Q`, shortened (`mini`, R6) and
checked once by the compiled checker before it is returned.  Only the
kernel's check of it makes it a proof.
-/
import PiDILL.SCCertifier
import PiDILL.Run

namespace PiDILL.SCP

open Proc

/-! ## Combinators -/

/-- `P` and its certificate `P ≡ P'` from a step. -/
abbrev Step := Proc × SCc

instance : Inhabited SCc := ⟨.refl .nil⟩

def maxName (P : Proc) : Name := (P.fn ++ P.bn).foldr max 0

/-! ## 1. Canonical bound names -/

/-- Every binder renamed to a fresh name, from the counter `n`.  The
body first: its binders then have fresh names, so the swap at the binder
renames only the binder's own name. -/
def canon : Nat → Proc → Proc × SCc × Nat
  | n, .nil => (.nil, .refl .nil, n)
  | n, .par P Q =>
    let (P', c, n₁) := canon n P
    let (Q', d, n₂) := canon n₁ Q
    (.par P' Q', .par c d, n₂)
  | n, .nu y P =>
    let (P', c, n₁) := canon n P
    (.nu n₁ (P'.swap y n₁), .trans (.nu y c) (.nu_rn y n₁ P'), n₁ + 1)
  | n, .inp x y P =>
    let (P', c, n₁) := canon n P
    (.inp x n₁ (P'.swap y n₁), .trans (.inp x y c) (.inp_rn x y n₁ P'), n₁ + 1)
  | n, .rep x y P =>
    let (P', c, n₁) := canon n P
    (.rep x n₁ (P'.swap y n₁), .trans (.rep x y c) (.rep_rn x y n₁ P'), n₁ + 1)
  | n, .out x y P =>
    let (P', c, n₁) := canon n P
    (.out x y P', .out x y c, n₁)
  | n, .inl x P =>
    let (P', c, n₁) := canon n P
    (.inl x P', .inl x c, n₁)
  | n, .inr x P =>
    let (P', c, n₁) := canon n P
    (.inr x P', .inr x c, n₁)
  | n, .case x P Q =>
    let (P', c, n₁) := canon n P
    let (Q', d, n₂) := canon n₁ Q
    (.case x P' Q', .case x c d, n₂)

/-! ## 2. Normal forms -/

/-- The binders and threads of `(νn⃗)(G₁ ∣ … ∣ Gₖ ∣ 0)`. -/
def stripNu : Proc → List Name × Proc
  | .nu n P => let (ns, X) := stripNu P; (n :: ns, X)
  | P => ([], P)

def spine : Proc → List Proc
  | .par t r => t :: spine r
  | _ => []

def lvl (P : Proc) : List Name × List Proc := let (ns, X) := stripNu P; (ns, spine X)

def nusC : List Name → SCc → SCc
  | [], c => c
  | n :: ns, c => .nu n (nusC ns c)

/-- `(νy)X ≡ X` where `y ∉ fn X`. -/
def gc (y : Name) (X : Proc) : SCc :=
  .symm (.trans (.symm (.par_nil X)) (.trans (.par (.refl X) (.symm (.nu_nil y)))
    (.trans (.nu_par y X .nil) (.nu y (.par_nil X)))))

/-- `(νy)(νn⃗)X ≡ (νn⃗)X` where `y ∉ fn X`. -/
def gcNu (y : Name) : List Name → Proc → SCc
  | [], X => gc y X
  | n :: ns, X => .trans (.nu_nu y n (nus ns X)) (.nu n (gcNu y ns X))

/-- `(νn⃗)X ∣ Z ≡ (νn⃗)(X ∣ Z)`. -/
def pullL : List Name → Proc → Proc → SCc
  | [], X, Z => .refl (.par X Z)
  | n :: ns, X, Z =>
    let W := nus ns X
    .trans (.par_comm (.nu n W) Z) (.trans (.nu_par n Z W)
      (.nu n (.trans (.par_comm Z W) (pullL ns X Z))))

/-- `X ∣ (νm⃗)Y ≡ (νm⃗)(X ∣ Y)`. -/
def pullR : List Name → Proc → Proc → SCc
  | [], X, Y => .refl (.par X Y)
  | m :: ms, X, Y => .trans (.nu_par m X (nus ms Y)) (.nu m (pullR ms X Y))

/-- `parL ts ∣ parL us ≡ parL (ts ++ us)`. -/
def app : List Proc → List Proc → SCc
  | [], us => .trans (.par_comm .nil (parL us)) (.par_nil (parL us))
  | t :: ts, us => .trans (.symm (.par_assoc t (parL ts) (parL us))) (.par (.refl t) (app ts us))

/-- A thread as a level of one thread. -/
def one (t : Proc) (c : SCc) : Step := (.par t .nil, .trans c (.symm (.par_nil t)))

/-- **The normal form**, with `P ≡ norm P`.  Bound names must be distinct
and not free (after `canon`). -/
def norm : Proc → Step
  | .nil => (.nil, .refl .nil)
  | .out x y B => let (B', c) := norm B; one (.out x y B') (.out x y c)
  | .inp x y B => let (B', c) := norm B; one (.inp x y B') (.inp x y c)
  | .rep x y B => let (B', c) := norm B; one (.rep x y B') (.rep x y c)
  | .inl x B => let (B', c) := norm B; one (.inl x B') (.inl x c)
  | .inr x B => let (B', c) := norm B; one (.inr x B') (.inr x c)
  | .case x A B =>
    let (A', c) := norm A
    let (B', d) := norm B
    one (.case x A' B') (.case x c d)
  | .nu y B =>
    let (B', c) := norm B
    let (ns, X) := stripNu B'
    if X.fn.contains y then (.nu y B', .nu y c)
    else (nus ns X, .trans (.nu y c) (gcNu y ns X))
  | .par A B =>
    let (A', c₁) := norm A
    let (B', c₂) := norm B
    let (ns, ts) := lvl A'
    let (ms, us) := lvl B'
    let X := parL ts
    let Y := parL us
    (nus (ns ++ ms) (parL (ts ++ us)),
      .trans (.par c₁ c₂) (.trans (pullL ns X (nus ms Y))
        (.trans (nusC ns (pullR ms X Y)) (nusC (ns ++ ms) (app ts us)))))

/-! ## 3. Matching -/

abbrev Ren := List (Name × Name)

def lk (θ : Ren) (n : Name) : Name := (θ.lookup n).getD n

/-- Every insertion of `a`. -/
def insE {α : Type} (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (insE a l).map (b :: ·)

def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => (perms l).flatMap (insE a)

mutual
/-- A level of `Q` matched to a level of `P`, extending `θ` (names of `Q`
to names of `P`). -/
partial def mlevel (θ : Ren) (L L' : List Name × List Proc) : Option Ren :=
  if L.1.length != L'.1.length then none
  else (perms L.1).findSome? fun ns' => mthreads (L'.1.zip ns' ++ θ) L.2 L'.2

partial def mthreads (θ : Ren) : List Proc → List Proc → Option Ren
  | [], [] => some θ
  | [], _ :: _ => none
  | t :: ts, us => (picks us).findSome? fun (u, r) =>
      (mthread θ t u).bind fun θ' => mthreads θ' ts r

partial def mthread (θ : Ren) (t u : Proc) : Option Ren :=
  match t, u with
  | .out x y B, .out x' y' B' =>
    if lk θ x' == x && lk θ y' == y then mlevel θ (lvl B) (lvl B') else none
  | .inp x y B, .inp x' y' B' => if lk θ x' == x then mlevel ((y', y) :: θ) (lvl B) (lvl B') else none
  | .rep x y B, .rep x' y' B' => if lk θ x' == x then mlevel ((y', y) :: θ) (lvl B) (lvl B') else none
  | .inl x B, .inl x' B' => if lk θ x' == x then mlevel θ (lvl B) (lvl B') else none
  | .inr x B, .inr x' B' => if lk θ x' == x then mlevel θ (lvl B) (lvl B') else none
  | .case x A B, .case x' A' B' =>
    if lk θ x' == x then (mlevel θ (lvl A) (lvl A')).bind fun θ' => mlevel θ' (lvl B) (lvl B')
    else none
  | _, _ => none
end

/-! ## 4. Renaming by the matching -/

def alphaRen (θ : Ren) : Proc → Step
  | .nil => (.nil, .refl .nil)
  | .par P Q => let (P', c) := alphaRen θ P; let (Q', d) := alphaRen θ Q; (.par P' Q', .par c d)
  | .nu y P =>
    let (P', c) := alphaRen θ P
    let w := lk θ y
    if w == y then (.nu y P', .nu y c) else (.nu w (P'.swap y w), .trans (.nu y c) (.nu_rn y w P'))
  | .inp x y P =>
    let (P', c) := alphaRen θ P
    let w := lk θ y
    if w == y then (.inp x y P', .inp x y c)
    else (.inp x w (P'.swap y w), .trans (.inp x y c) (.inp_rn x y w P'))
  | .rep x y P =>
    let (P', c) := alphaRen θ P
    let w := lk θ y
    if w == y then (.rep x y P', .rep x y c)
    else (.rep x w (P'.swap y w), .trans (.rep x y c) (.rep_rn x y w P'))
  | .out x y P => let (P', c) := alphaRen θ P; (.out x y P', .out x y c)
  | .inl x P => let (P', c) := alphaRen θ P; (.inl x P', .inl x c)
  | .inr x P => let (P', c) := alphaRen θ P; (.inr x P', .inr x c)
  | .case x P Q =>
    let (P', c) := alphaRen θ P; let (Q', d) := alphaRen θ Q; (.case x P' Q', .case x c d)

/-! ## 5. Reordering, names now equal -/

mutual
partial def eqvL (L L' : List Name × List Proc) : Bool :=
  L.1.length == L'.1.length && L.1.all (L'.1.contains ·) && eqvTs L.2 L'.2

partial def eqvTs : List Proc → List Proc → Bool
  | [], l => l.isEmpty
  | t :: ts, us => (picks us).any fun (u, r) => eqvT t u && eqvTs ts r

partial def eqvT (t u : Proc) : Bool :=
  match t, u with
  | .out x y B, .out x' y' B' => x == x' && y == y' && eqvL (lvl B) (lvl B')
  | .inp x y B, .inp x' y' B' => x == x' && y == y' && eqvL (lvl B) (lvl B')
  | .rep x y B, .rep x' y' B' => x == x' && y == y' && eqvL (lvl B) (lvl B')
  | .inl x B, .inl x' B' => x == x' && eqvL (lvl B) (lvl B')
  | .inr x B, .inr x' B' => x == x' && eqvL (lvl B) (lvl B')
  | .case x A B, .case x' A' B' => x == x' && eqvL (lvl A) (lvl A') && eqvL (lvl B) (lvl B')
  | _, _ => false
end

/-- `(νcur)X ≡ (νn)(ν(cur minus n))X`. -/
def toFront (n : Name) : List Name → Proc → SCc
  | [], X => .refl X
  | a :: cur, X =>
    if a == n then .refl (nus (a :: cur) X)
    else .trans (.nu a (toFront n cur X)) (.nu_nu a n (nus (cur.erase n) X))

/-- `(νcur)X ≡ (νtarget)X`. -/
def sortNus : List Name → List Name → Proc → SCc
  | [], cur, X => .refl (nus cur X)
  | n :: tg, cur, X => .trans (toFront n cur X) (.nu n (sortNus tg (cur.erase n) X))

/-- `parL l ≡ l[i] ∣ parL (l without its i-th)`. -/
def frontIdx : Nat → List Proc → SCc
  | _, [] => .refl .nil
  | 0, a :: l => .refl (parL (a :: l))
  | i + 1, a :: l =>
    let u := l.getD i .nil
    let l' := l.eraseIdx i
    .trans (.par (.refl a) (frontIdx i l)) (.trans (.par_assoc a u (parL l'))
      (.trans (.par (.par_comm a u) (.refl (parL l'))) (.symm (.par_assoc u a (parL l')))))

mutual
/-- A level of `Q` (renamed) to the level of `P`. -/
partial def levelCert (B B' : Proc) : SCc :=
  let (ms, us) := lvl B
  let (ns, ts) := lvl B'
  .trans (sortNus ns ms (parL us)) (nusC ns (threadsCert us ts))

/-- `parL us ≡ parL ts`, the threads of `ts` in turn found in `us`. -/
partial def threadsCert (us : List Proc) : List Proc → SCc
  | [] => .refl (parL us)
  | t :: ts =>
    match (List.range us.length).find? fun i => eqvT t (us.getD i .nil) with
    | none => .refl (parL us)
    | some i =>
      let u := us.getD i .nil
      .trans (frontIdx i us) (.par (threadCert u t) (threadsCert (us.eraseIdx i) ts))

partial def threadCert (u t : Proc) : SCc :=
  match u, t with
  | .out x y B, .out _ _ B' => .out x y (levelCert B B')
  | .inp x y B, .inp _ _ B' => .inp x y (levelCert B B')
  | .rep x y B, .rep _ _ B' => .rep x y (levelCert B B')
  | .inl x B, .inl _ B' => .inl x (levelCert B B')
  | .inr x B, .inr _ B' => .inr x (levelCert B B')
  | .case x A B, .case _ A' B' => .case x (levelCert A A') (levelCert B B')
  | u, _ => .refl u
end

/-! ## Shortening (R6) -/

def reflOf : SCc → Option Proc
  | .refl P => some P
  | _ => none

def isRefl (c : SCc) : Bool := (reflOf c).isSome

/-- A congruence step whose premises are all `refl`, made one `refl`. -/
def cong1 (f : Proc → Proc) (k : SCc → SCc) (c : SCc) : SCc :=
  match reflOf c with
  | some P => .refl (f P)
  | none => k c

def cong2 (f : Proc → Proc → Proc) (k : SCc → SCc → SCc) (c d : SCc) : SCc :=
  match reflOf c, reflOf d with
  | some P, some Q => .refl (f P Q)
  | _, _ => k c d

/-- Steps that prove `P ≡ P` taken out of compositions, and congruences
of such steps made one. -/
def mini : SCc → SCc
  | .trans c d =>
    let c' := mini c
    let d' := mini d
    if isRefl c' then d' else if isRefl d' then c' else .trans c' d'
  | .symm c => let c' := mini c; if isRefl c' then c' else .symm c'
  | .par c d => cong2 .par .par (mini c) (mini d)
  | .nu y c => cong1 (.nu y) (.nu y) (mini c)
  | .out x y c => cong1 (.out x y) (.out x y) (mini c)
  | .inp x y c => cong1 (.inp x y) (.inp x y) (mini c)
  | .rep x y c => cong1 (.rep x y) (.rep x y) (mini c)
  | .inl x c => cong1 (.inl x) (.inl x) (mini c)
  | .inr x c => cong1 (.inr x) (.inr x) (mini c)
  | .case x c d => cong2 (.case x) (.case x) (mini c) (mini d)
  | c => c

/-- The number of constructors of a certificate (its processes not
counted). -/
def nodes : SCc → Nat
  | .symm c | .nu _ c | .out _ _ c | .inp _ _ c | .rep _ _ c | .inl _ c | .inr _ c => nodes c + 1
  | .trans c d | .par c d | .case _ c d => nodes c + nodes d + 1
  | _ => 1

/-! ## The producer -/

/-- The widest level of a normal form (binders at one level). -/
partial def width (P : Proc) : Nat :=
  let (ns, ts) := lvl P
  ts.foldl (fun m t => max m (match t with
    | .out _ _ B | .inp _ _ B | .rep _ _ B | .inl _ B | .inr _ B => width B
    | .case _ A B => max (width A) (width B)
    | _ => 0)) ns.length

def depth : Proc → Nat
  | .nil => 0
  | .par P Q | .case _ P Q => max (depth P) (depth Q) + 1
  | .nu _ P => depth P
  | .out _ _ P | .inp _ _ P | .rep _ _ P | .inl _ P | .inr _ P => depth P + 1

/-- A cheap reason (free names, counts of prefixes), if one exists. -/
def cheap (P Q : Proc) : Option SCr :=
  let s : SCongSpec := (P, Q)
  match (P.fn ++ Q.fn).find? (fun n => (SCr.fn n).check s) with
  | some n => some (.fn n)
  | none =>
    let gd := (List.range 6).flatMap fun g => (List.range (max (depth P) (depth Q) + 1)).map (g, ·)
    (gd.find? fun (g, d) => (SCr.count g d).check s).map fun (g, d) => .count g d

/-- A certificate of `P ≡ₛ Q` through the normal forms, if they match
(every level at most `budget` binders wide). -/
def findCert (P Q : Proc) (budget : Nat) : Option SCc ⊕ Unit :=
  let base := max (maxName P) (maxName Q) + 1
  let (P₁, cp₁, n₁) := canon base P
  let (Q₁, cq₁, _) := canon n₁ Q
  let (NP, cp₂) := norm P₁
  let (NQ, cq₂) := norm Q₁
  if max (width NP) (width NQ) > budget then .inr ()
  else match mlevel [] (lvl NP) (lvl NQ) with
    | none => .inl none
    | some θ =>
      let (NQ', cq₃) := alphaRen θ NQ
      let cq₄ := levelCert NQ' NP
      let c := mini (.trans (.trans cp₁ cp₂) (.symm (.trans cq₁ (.trans cq₂ (.trans cq₃ cq₄)))))
      .inl (if c.check == some (P, Q) then some c else none)

/-- **The producer**: a certificate, a reason against, or a flag (a level
wider than the budget, or a certificate the compiled check refused: a
defect of the producer, reported, never a refutation). -/
def produce (P Q : Proc) (budget : Nat) : Certify.Verdict SCc SCr :=
  match findCert P Q budget with
  | .inr () => match cheap P Q with
    | some r => .fail r
    | none => .flag
  | .inl (some c) => .pass c
  | .inl none => match cheap P Q with
    | some r => .fail r
    | none => if scongB P Q then .flag else .fail .nf

/-- The cheap invariants alone: a reason, or a flag where they settle
nothing. -/
def refuteCheap (P Q : Proc) : Certify.Verdict SCc SCr :=
  match cheap P Q with
  | some r => .fail r
  | none => .flag

/-- **The engine** of G8: the two certifiers and the producer. -/
def engine : Certify.Engine SCongSpec SCc SCr SCongHolds where
  yes := scongCertifier
  no := scongRefuter
  produce s n := produce s.1 s.2 n

end PiDILL.SCP
