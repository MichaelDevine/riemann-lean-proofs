/-
Michael Devine
mike@circumjovial.com
https://circumjovial.com
-/
import M40Structural
import M40Ordinary

namespace M40Maps
open M40Ordinary M40Witness

def coeff (b : Block) (r : Row) (j : Nat) : ℚ :=
  ((rowEntry r j : Int) : ℚ) * (2:ℚ)^(-rowEntry b.exponents j) / b.denominator

def gram (b : Block) : Option Nat → Option Nat → ℚ
  | some i, some j => (b.rows.toList.map (fun r => coeff b r i * coeff b r j)).sum
  | _, _ => 0

/-- Ordered coordinates are empty=0 and letter c=c+1. -/
def pairs : Word → List (Nat × Nat)
  | .empty => [(0,0)]
  | .one a => [(a+1,0),(0,a+1)]
  | .two a b => if a=b then [(a+1,b+1)] else [(a+1,b+1),(b+1,a+1)]

def splitPairs (t : Nat) (w : Word) : List (Nat × Nat) :=
  (pairs w).filter (fun z => decide (z.1≤2*t ∧ z.2≤2*(40-t)))

def vb (b : Block) (t : Nat) (u v : Word) : ℚ :=
  let cols := 1+2*(40-t)
  ((splitPairs t u).map (fun i => ((splitPairs t v).map (fun j =>
    gram b (some (j.1*cols+i.2)) (some (i.1*cols+j.2)))).sum)).sum

def column (t : Nat) : Word → Option Nat
  | .empty => some (t*t)
  | .one c => if c+1≤2*t then some (t*t+c+1) else none
  | .two _ _ => none

def firstPart (b : Block) (u v : Word) : ℚ :=
  let rows := List.range 40
  let total := (rows.map fun t =>
    (rows.map fun s => gram b (column t u) (column s v)).sum).sum
  let diagonal := (rows.map fun t => gram b (column t u) (column t v)).sum
  (-2 : ℚ) * total + (40 / psi) * diagonal

def predecessors : Word → List (Word × Nat)
  | .empty => []
  | .one a => [(.empty,a)]
  | .two a b => if a=b then [(.one a,b)] else [(.one a,b),(.one b,a)]

def tentCoeffs (c : Nat) : List (Nat × ℚ) :=
  let b := c/2
  if c%2=0 then [(b,-40*(1-center b)),(b+1,-40*center b)]
  else [(b,40),(b+1,-40)]

def directed (b : Block) (u v : Word) : ℚ :=
  ((predecessors u).map (fun z => ((tentCoeffs z.2).map (fun h =>
    h.2 * ((List.range (40-h.1)).map (fun i => gram b (column i z.1) (column (i+h.1) v))).sum)).sum)).sum

def lf (b : Block) (u v : Word) : ℚ := firstPart b u v + directed b u v + directed b v u

def z (u v : Word) : ℚ :=
  (((1004605085 : ℚ)/1000000000)^2 * lf LFZ_40 u v) + (((999690087 : ℚ)/1000000000)^2 * vb VB40_4Z 4 u v) + (((1007574850 : ℚ)/1000000000)^2 * vb VB40_8Z 8 u v) + (((1012267438 : ℚ)/1000000000)^2 * vb VB40_12Z 12 u v) +
    (((1007744996 : ℚ)/1000000000)^2 * vb VB40_16Z 16 u v) + (((1006318458 : ℚ)/1000000000)^2 * vb VB40_20Z 20 u v)

def k (u v : Word) : ℚ :=
  (if u=Word.empty ∧ v=Word.empty then 1 else 0) + z u v -
    ((((999859795 : ℚ)/1000000000)^2 * vb VB40_8Y 8 u v) + (((998967898 : ℚ)/1000000000)^2 * vb VB40_12Y 12 u v) + (((1007685912 : ℚ)/1000000000)^2 * vb VB40_16Y 16 u v) + (((1006325148 : ℚ)/1000000000)^2 * vb VB40_20Y 20 u v))

example : splitPairs 4 (.two 0 0) = [(1,1)] := by decide
example : splitPairs 4 (.two 0 40) = [(1,41)] := by decide
example : predecessors (.two 0 0) = [(.one 0,0)] := by decide

def controlBlock : Block := ⟨2, 2, #["#"], #[#["%@"]]⟩

example : gram controlBlock (some 0) (some 1) = -3/2 := by decide +kernel
example : vb controlBlock 4 .empty .empty = 9/4 := by decide +kernel

end M40Maps
