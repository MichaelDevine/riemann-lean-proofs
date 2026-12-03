/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Exact marked Heap–Li–Zhao kernel in the board normalization.
   A term represents k * z^d * S^s * U^u * (S+U)^v.
   z scales all three zeta shifts simultaneously. The lists below represent
   formal sums. Addition of equal monomials can be delayed by linearity. -/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace FortyBoxGram

structure Term where
  coeff : ℚ
  degree : ℕ
  s : ℤ
  u : ℤ
  v : ℤ
  deriving Inhabited

abbrev Sum := List Term

def atom (k : ℚ) (d : ℕ) (s u v : ℤ) : Sum := [⟨k,d,s,u,v⟩]
def one : Sum := atom 1 0 0 0 0
def scale (c : ℚ) (p : Sum) : Sum := p.map fun t => { t with coeff := c*t.coeff }

def times (p q : Sum) : Sum :=
  p.flatMap fun t => (q.filter fun w => t.degree + w.degree ≤ 4).map fun w =>
    ⟨t.coeff*w.coeff,t.degree+w.degree,t.s+w.s,t.u+w.u,t.v+w.v⟩

def product (marks : List ℕ) (h : ℕ → Sum) : Sum :=
  marks.foldl (fun p r => times p (h r)) one

def invShift (left : Bool) (b : ℤ) (p : ℕ) : Sum :=
  (List.range 5).map fun k =>
    let c : ℚ := (((p+k-1).choose k : ℚ) * (-(b : ℚ))^k)
    let expo : ℤ := -((p+k : ℕ) : ℤ)
    ⟨c,k,(if left then expo else 0),(if left then 0 else expo),0⟩

def linearShift (left : Bool) (b : ℤ) : Sum :=
  atom 1 0 (if left then 1 else 0) (if left then 0 else 1) 0 ++ atom b 1 0 0 0

def leftMark (b : ℤ) (r : ℕ) : Sum :=
  scale (r.factorial : ℚ)
    (atom 1 0 0 0 (-((r+1 : ℕ) : ℤ)) ++ scale (-1) (invShift true b (r+1)))

def rightI (a c : ℤ) (r : ℕ) : Sum :=
  let e : ℤ := -((r+1 : ℕ) : ℤ)
  scale (r.factorial : ℚ) (atom 1 0 0 0 e ++ atom 1 0 0 e 0 ++
    scale (-1) (invShift false a (r+1)) ++ scale (-1) (invShift false c (r+1)))

def rightJ (a : ℤ) (r : ℕ) : Sum :=
  scale (r.factorial : ℚ)
    (atom 1 0 0 0 (-((r+1 : ℕ) : ℤ)) ++ scale (-1) (invShift false a (r+1)))

def common (r s : ℕ) : Sum :=
  atom ((r+s+1).factorial : ℚ) 0 0 0 (-((r+s+2 : ℕ) : ℤ))

def choices : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | x :: xs => (x,xs) :: (choices xs).map (fun z => (z.1,x :: z.2))

/-- Ordered copies of a repeated label are distinguished. Only cross-side
pairs can occupy the same prime. The certificate has at most two per side. -/
def matchings (ls rs : List ℕ) (l r : ℕ → Sum) : Sum :=
  let singles := (choices ls).flatMap fun i => (choices rs).flatMap fun j =>
    times (common i.1 j.1) (times (product i.2 l) (product j.2 r))
  let doubles := match ls, rs with
    | [i,j], [k,n] => times (common i k) (common j n) ++ times (common i n) (common j k)
    | _, _ => []
  times (product ls l) (product rs r) ++ singles ++ doubles

/-- Coefficient of z^degree in exp(k z) times a list of formal terms. -/
def expCoeff (k : ℤ) (degree : ℕ) (p : Sum) : Sum :=
  (p.filter fun t => t.degree ≤ degree).map fun t =>
    let d := degree-t.degree
    { t with degree := 0, coeff := t.coeff*(k : ℚ)^d/(d.factorial : ℚ) }

def iPart (a b c k : ℤ) (ls rs : List ℕ) : Sum :=
  let base := times (linearShift true b) (times (linearShift false a) (linearShift false c))
  let pref := atom ((b : ℚ) / ((a+b : ℤ) * (b+c : ℤ) : ℤ)) 0 0 (-1) (-1)
  expCoeff k 4 (times (times pref base) (matchings ls rs (leftMark b) (rightI a c)))

def jPart (a b k : ℤ) (ls rs : List ℕ) : Sum :=
  let base := times (linearShift true b) (linearShift false a)
  let pref := atom ((1 : ℚ) / (a+b : ℤ)) 0 0 0 (-1)
  expCoeff k 3 (times (times pref base) (matchings ls rs (leftMark b) (rightJ a)))

def nodes : List ℕ := [0,1]

def sumI (ls rs : List ℕ) : Sum :=
  nodes.flatMap fun da => nodes.flatMap fun db => nodes.flatMap fun dc =>
    let a : ℤ := 1 + (da : ℤ)
    let b : ℤ := 4 + (db : ℤ)
    let c : ℤ := 8 + (dc : ℤ)
    scale ((-1 : ℚ)^(3-da-db-dc))
      (iPart a b c 0 ls rs ++ iPart (-b) (-a) c (-a-b) ls rs ++
       iPart a (-c) (-b) (-b-c) ls rs)

def sumJ (ls rs : List ℕ) : Sum :=
  nodes.flatMap fun da => nodes.flatMap fun db =>
    let a : ℤ := 1 + (da : ℤ)
    let b : ℤ := 4 + (db : ℤ)
    scale ((-1 : ℚ)^(2-da-db))
      (jPart a b 0 ls rs ++ jPart (-b) (-a) (-a-b) ls rs)

def terms (ls rs : List ℕ) : Sum :=
  sumI ls rs ++ ((sumI rs ls).map fun t => { t with s := t.u, u := t.s }) ++ sumJ ls rs

/-- Mellin inversion of S^a U^b/(S+U)^c against the two taper monomials. -/
def betaValue (m j : ℕ) (a b : ℤ) (c : ℕ) (θ : ℚ) : ℚ :=
  let v := (m : ℤ)-a
  let w := (j : ℤ)-b
  if v < 0 ∨ w < 0 then 0 else
    let i := v.toNat
    let k := w.toNat
    (m.factorial : ℚ)*j.factorial*(i+k).factorial /
      ((i.factorial : ℚ)*k.factorial*(i+k+c).factorial) * θ^((c : ℤ)-a-b)

def evalTerm (m j : ℕ) (θ : ℚ) (t : Term) : ℚ :=
  if t.v ≤ 0 then t.coeff * betaValue m j t.s t.u (-t.v).toNat θ else
    let n := t.v.toNat
    t.coeff * ((List.range (n+1)).map fun k =>
      (n.choose k : ℚ) * betaValue m j (t.s + (k : ℤ)) (t.u + ((n-k : ℕ) : ℤ)) 0 θ).sum

def gram (ls : List ℕ) (m : ℕ) (rs : List ℕ) (j : ℕ) (θ : ℚ) : ℚ :=
  ((terms ls rs).map (evalTerm m j θ)).sum

end FortyBoxGram
