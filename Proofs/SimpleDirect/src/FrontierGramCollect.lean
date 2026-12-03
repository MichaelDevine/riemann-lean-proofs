/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Collect equal Mellin exponents once for every pair of detector labels.
   Every taper on those labels reuses the collected linear functional. -/
import MarkedGramKernel
import Mathlib.Tactic.Ring
open FortyBoxGram
namespace FrontierGramCollect

structure Index where
  s : ℤ
  u : ℤ
  v : ℤ
  deriving DecidableEq, Ord

inductive Coeffs where
  | empty
  | branch (left : Coeffs) (key : Index) (weight : ℚ) (right : Coeffs)
  deriving Inhabited

def Coeffs.add (key : Index) (c : ℚ) : Coeffs → Coeffs
  | .empty => .branch .empty key c .empty
  | .branch l k w r =>
    if key=k then .branch l k (w+c) r
    else if compare key k == .lt then .branch (l.add key c) k w r
    else .branch l k w (r.add key c)

def Coeffs.pair (f : Index → ℚ) : Coeffs → ℚ
  | .empty => 0
  | .branch l k w r => l.pair f + w*f k + r.pair f

theorem pair_add (h : Coeffs) (k : Index) (c : ℚ) (f : Index → ℚ) :
    (h.add k c).pair f=h.pair f+c*f k := by
  induction h with
  | empty => simp [Coeffs.add,Coeffs.pair]
  | branch l j w r il ir =>
    by_cases e : k=j
    · subst k; simp [Coeffs.add,Coeffs.pair]; ring
    · by_cases lt : compare k j == .lt <;>
        simp [Coeffs.add,Coeffs.pair,e,lt,il,ir] <;> ring

def idx (t : Term) : Index := ⟨t.s,t.u,t.v⟩
def accumulate (h : Coeffs) (t : Term) : Coeffs :=
  if t.coeff=0 then h else h.add (idx t) t.coeff

def compact (ls rs : List ℕ) : Coeffs :=
  (terms ls rs).foldl accumulate .empty

def price (m j : ℕ) (θ : ℚ) (k : Index) : ℚ :=
  evalTerm m j θ ⟨1,0,k.s,k.u,k.v⟩

private theorem scale_price (m j : ℕ) (θ : ℚ) (t : Term) :
    evalTerm m j θ t=t.coeff*price m j θ (idx t) := by
  simp only [evalTerm,price,idx,one_mul]; split <;> rfl

private theorem pair_fold (ts : List Term) (h : Coeffs) (m j : ℕ) (θ : ℚ) :
    (ts.foldl accumulate h).pair (price m j θ)=h.pair (price m j θ)+(ts.map (evalTerm m j θ)).sum := by
  induction ts generalizing h with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,scale_price]
    by_cases hz : t.coeff=0
    · simp [accumulate,hz]
    · simp [accumulate,hz,pair_add,add_assoc]

theorem compact_correct (ls rs : List ℕ) (m j : ℕ) (θ : ℚ) :
    (compact ls rs).pair (price m j θ)=gram ls m rs j θ := by
  simp [compact,pair_fold,Coeffs.pair,gram]

end FrontierGramCollect
