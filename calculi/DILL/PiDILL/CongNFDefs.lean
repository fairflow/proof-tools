/-
Normal forms of nameless processes (`CongT.lean`) and their matching, for
G8c (brief 2-3): definitions only.

A **level** `(k, ts)` stands for `ν^k (t₁ ∣ … ∣ tₘ)`: in each thread the
indices below `k` are the level's binders, an index `i ≥ k` is the index
`i - k` outside.  A **thread** `Th.mk g xs k ts k₂ ts₂` is a prefix (tag
`g`: 0 output, 1 input, 2 replicated input, 3 left choice, 4 right
choice, 5 case offer) on the names `xs`, with the body `(k, ts)` (under
one more binder for an input, `bnd g = 1`) and, for a case offer only,
the second body `(k₂, ts₂)`.

`nf` puts a process in normal form (restrictions pulled out, `0` and
unused restrictions dropped, parallel compositions flattened);
`decTh ρ t t'` asks whether `t` renamed by `ρ` matches `t'`, up to a
permutation of the binders of each level and of its threads, by an
exhaustive search.  `decT D D'` compares the normal forms.

Theory file: it ends with its bound on axioms.
-/
import PiDILL.CongT
import PiDILL.Run

namespace PiDILL.CD

/-! ## Renamings of indices -/

/-- A renaming carried under `k` binders. -/
def liftN (k : Nat) (ρ : Nat → Nat) (i : Nat) : Nat := if i < k then i else ρ (i - k) + k

/-- `σ` on the `k` binders of a level, `ρ` outside them. -/
def oplus (ρ : Nat → Nat) (k : Nat) (σ : Nat → Nat) (i : Nat) : Nat :=
  if i < k then σ i else ρ (i - k) + k

/-- The number of binders a prefix puts over its (first) body. -/
def bnd (g : Nat) : Nat := if g = 1 then 1 else if g = 2 then 1 else 0

/-- The index `k` taken out: those above it move down. -/
def unsh (k i : Nat) : Nat := if i < k then i else i - 1

/-- The values from `m` on moved up by one. -/
def skip (m v : Nat) : Nat := if v < m then v else v + 1

/-- The inverse of `skip m`, off `m`. -/
def unskip (m v : Nat) : Nat := if v < m then v else v - 1

/-! ## Threads -/

/-- **A thread** of a normal form. -/
inductive Th where
  | mk (g : Nat) (xs : List V) (k : Nat) (ts : List Th) (k₂ : Nat) (ts₂ : List Th)

mutual
/-- A thread renamed by `ρ` (on the indices that point outside it). -/
def Th.ren (ρ : Nat → Nat) : Th → Th
  | .mk g xs k ts k₂ ts₂ =>
    .mk g (xs.map (V.ren ρ)) k (renL (liftN k (liftN (bnd g) ρ)) ts) k₂ (renL (liftN k₂ ρ) ts₂)
/-- Each thread renamed. -/
def renL (ρ : Nat → Nat) : List Th → List Th
  | [] => []
  | t :: l => t.ren ρ :: renL ρ l
end

mutual
/-- Does the thread use the outside index `i`? -/
def Th.uses (i : Nat) : Th → Bool
  | .mk g xs k ts k₂ ts₂ => decide (V.b i ∈ xs) || usesL (i + bnd g + k) ts || usesL (i + k₂) ts₂
/-- Does one of the threads use `i`? -/
def usesL (i : Nat) : List Th → Bool
  | [] => false
  | t :: l => t.uses i || usesL i l
end

/-! ## Permutations of the binders of a level -/

/-- The permutations of `0, …, k-1`, as functions: from one of `k`, with
`k` sent to `m` and the values from `m` on moved up. -/
def permsK : Nat → List (Nat → Nat)
  | 0 => [fun i => i]
  | k + 1 => (permsK k).flatMap fun π =>
      (List.range (k + 1)).map fun m => fun i => if i < k then skip m (π i) else m

/-! ## Matching -/

mutual
/-- **Does `t` renamed by `ρ` match `t'`?**  The same prefix on the
renamed names, and each body matched: the same number of binders, a
permutation of them, and the threads matched one to one. -/
def decTh (ρ : Nat → Nat) : Th → Th → Bool
  | .mk g xs k ts k₂ ts₂, .mk g' xs' k' ts' k₂' ts₂' =>
    (g == g' && xs.map (V.ren ρ) == xs') &&
    ((k == k' && (permsK k).any fun π => decL (oplus (liftN (bnd g) ρ) k π) ts ts') &&
     (k₂ == k₂' && (permsK k₂).any fun π => decL (oplus ρ k₂ π) ts₂ ts₂'))
/-- The threads matched one to one, every pairing tried. -/
def decL (ρ : Nat → Nat) : List Th → List Th → Bool
  | [], l' => l'.isEmpty
  | t :: r, l' => (picks l').any fun p => decTh ρ t p.1 && decL ρ r p.2
end

/-- A level: `k` binders over a list of threads. -/
abbrev Lv : Type := Nat × List Th

/-- Two levels matched. -/
def decLv (ρ : Nat → Nat) (N N' : Lv) : Bool :=
  N.1 == N'.1 && (permsK N.1).any fun π => decL (oplus ρ N.1 π) N.2 N'.2

/-! ## The normal form -/

/-- A level renamed. -/
def Lv.ren (ρ : Nat → Nat) (N : Lv) : Lv := (N.1, renL (liftN N.1 ρ) N.2)

/-- Two levels in parallel: the binders of the second innermost. -/
def merge (N M : Lv) : Lv :=
  (N.1 + M.1, renL (· + M.1) N.2 ++ renL (liftN M.1 (· + N.1)) M.2)

/-- A restriction over a level: one more binder if it is used, else the
index taken out. -/
def bind (N : Lv) : Lv :=
  if usesL N.1 N.2 then (N.1 + 1, N.2) else (N.1, renL (unsh N.1) N.2)

/-- A level of one thread. -/
def pre (g : Nat) (xs : List V) (N M : Lv) : Lv := (0, [.mk g xs N.1 N.2 M.1 M.2])

/-- **The normal form** of a nameless process. -/
def nf : T → Lv
  | .nil => (0, [])
  | .par A B => merge (nf A) (nf B)
  | .nu A => bind (nf A)
  | .out x y A => pre 0 [x, y] (nf A) (0, [])
  | .inp x A => pre 1 [x] (nf A) (0, [])
  | .rep x A => pre 2 [x] (nf A) (0, [])
  | .inl x A => pre 3 [x] (nf A) (0, [])
  | .inr x A => pre 4 [x] (nf A) (0, [])
  | .case x A B => pre 5 [x] (nf A) (nf B)

/-- **The decision**: the normal forms matched. -/
def decT (D D' : T) : Bool := decLv (fun i => i) (nf D) (nf D')

/-! ## Back to processes -/

/-- `ν^k A`. -/
def nus : Nat → T → T
  | 0, A => A
  | k + 1, A => .nu (nus k A)

/-- `A₁ ∣ (A₂ ∣ ( … ∣ 0))`. -/
def parT : List T → T
  | [] => .nil
  | A :: l => .par A (parT l)

/-- The prefix of tag `g`. -/
def mkT (g : Nat) (xs : List V) (A B : T) : T :=
  match g, xs with
  | 0, [x, y] => .out x y A
  | 1, [x] => .inp x A
  | 2, [x] => .rep x A
  | 3, [x] => .inl x A
  | 4, [x] => .inr x A
  | 5, [x] => .case x A B
  | _, _ => .nil

mutual
/-- A thread as a process. -/
def Th.emb : Th → T
  | .mk g xs k ts k₂ ts₂ => mkT g xs (nus k (parT (embL ts))) (nus k₂ (parT (embL ts₂)))
/-- Each thread as a process. -/
def embL : List Th → List T
  | [] => []
  | t :: l => t.emb :: embL l
end

/-- A level as a process. -/
def Lv.emb (N : Lv) : T := nus N.1 (parT (embL N.2))

end PiDILL.CD

#axioms_within_file [propext, Quot.sound]
