/-
Michael Devine
mike@circumjovial.com
https://circumjovial.com
-/
import M40Ordinary

namespace M40Mixed
open M40Ordinary

set_option maxRecDepth 32768

abbrev Letter := Nat × Nat

def θ : ℚ := psi/2
def fact (n : Nat) : ℚ := ↑(Nat.factorial n)

/-- Coefficient of x^i after translating the bin polynomial by h locally. -/
def mono (c p h i : Nat) : ℚ :=
  let base := fun k =>
    if k≤p then (Nat.choose p k : ℚ) * ((c/2+h : Nat):ℚ)^(p-k) / (40:ℚ)^p else 0
  if c%2=0 then base i
  else ((h:ℚ)-center (c/2))*base i + (if i=0 then 0 else base (i-1))

def cm (c p : Nat) : ℚ :=
  ((List.range (p+2)).map (fun i => mono c p 0 i / (i+1:ℚ))).sum / 40

/-- Dirichlet simplex integral of x^i y^k (c-x-y)^j, with unused variables omitted. -/
def simplex (d i k j cut : Nat) : ℚ :=
  if cut=0 then 0 else
    (cut:ℚ)^(i+k+j+d) * fact i * fact k * fact j /
      ((20:ℚ)^j * (40:ℚ)^d * fact (i+k+j+d))

def oneCorner (c p j h : Nat) : ℚ :=
  ((List.range (p+2)).map (fun i =>
    mono c p h i * simplex 1 i 0 j (20 - (c/2+h)))).sum

def twoCorner (c p e q j h l : Nat) : ℚ :=
  ((List.range (p+2)).map (fun i => ((List.range (q+2)).map (fun k =>
    mono c p h i * mono e q l k * simplex 2 i k j (20-(c/2+e/2+h+l)))).sum)).sum

def trunc (ls : List Letter) (j : Nat) : ℚ :=
  match ls with
  | [] => 1
  | [(c,p)] => oneCorner c p j 0-oneCorner c p j 1
  | [(c,p),(e,q)] => twoCorner c p e q j 0 0 - twoCorner c p e q j 1 0 -
                       twoCorner c p e q j 0 1 + twoCorner c p e q j 1 1
  | _ => 0

def unm (l : List Nat) (j : Nat) : ℚ := trunc (l.map (fun c => (c,0))) j

def oneMark (l : List Nat) (j r : Nat) : ℚ :=
  match l with
  | [a] => trunc [(a,r+1)] j
  | [a,b] => trunc [(a,r+1),(b,0)] j + trunc [(a,0),(b,r+1)] j
  | _ => 0

def twoMark (l : List Nat) (j r s : Nat) : ℚ :=
  match l with
  | [a,b] => trunc [(a,r+1),(b,s+1)] j + trunc [(a,s+1),(b,r+1)] j
  | _ => 0

def freeBeta (p j : Nat) : ℚ := θ^(p+1) * fact p * fact j / fact (p+j+1)

def part (l r labels : List Nat) (j : Nat) : ℚ :=
  let weight (k : Nat) := (r.map (fun c => cm c k)).prod
  let linear (k : Nat) := match r with
    | [] => 0
    | [a] => cm a k
    | [a,b] => cm a k * cm b 0 + cm a 0 * cm b k
    | _ => 0
  let pair := if r.length=2 then weight 1 else 0
  let unit := weight 0
  let f := unit/2 - psi * linear 1 + psi^2 * (pair - linear 2/2)
  let v := unit - psi * linear 1
  let common (t : Nat → ℚ) := f*t j+v*θ*t (j+1)/(j+1:ℚ)
  let free (a : Nat) (t : Nat → ℚ) :=
    v*freeBeta (a+1) j*t (a+j+2) -
      unit*(a:ℚ)/(2*((a:ℚ)+2))*freeBeta (a+2) j*t (a+j+3)
  match labels with
  | [] => common (unm l)
  | [a] => psi^(a+1)*common (fun k => oneMark l k a) + free a (unm l)
  | [a,b] =>
    psi^(a+b+2)*common (fun k => twoMark l k a b) +
    psi^(a+1)*free b (fun k => oneMark l k a) +
    psi^(b+1)*free a (fun k => oneMark l k b) +
    unit*fact (a+1)*fact (b+1)/fact (a+b+3)*freeBeta (a+b+3) j*unm l (a+b+j+4)
  | _ => 0

def mixed (labels : List Nat) (j : Nat) : Word → ℚ
  | .empty => part [] [] labels j
  | .one a => part [] [a] labels j - part [a] [] labels j
  | .two a b => part [] [a,b] labels j - part [a] [b] labels j -
                  part [b] [a] labels j + part [a,b] [] labels j

example : mixed [] 1 .empty = 1/2 + θ/2 := by
  norm_num [mixed, part, unm, trunc, θ, psi]



set_option maxHeartbeats 0

example : mixed [1] 1 (.one 78) =
    (-999999999969333333333419333333333249333333333361 : ℚ) / 102400000000000000000000000000000000000000000000000000 := by decide +kernel

example : mixed [1, 1] 1 (.two 0 0) =
    (-432713116400562481195768408897275134307558835974508431137569016187439152763731 : ℚ) / 2621440000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel

end M40Mixed
