/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import M40Mixed

namespace M40Clipped
open M40Ordinary M40Mixed

abbrev Direction := Nat × Nat

def directions : List Direction :=
  (List.range 19).flatMap (fun k => (List.range 5).map (fun p => (k+1,p+1)))

def endpoint (k : Nat) : ℚ := (k : ℚ) / 20

def monomialMoment (k p j : Nat) : ℚ :=
  (endpoint k)^(p+j+1) * fact j * fact p / fact (p+j+1)

def legCoefficient (k p j : Nat) : ℚ :=
  ((List.range (j+1)).map (fun i => (-1:ℚ)^(j-i) *
    (j.choose i : ℚ) * ((j+i).choose i : ℚ) * monomialMoment k p i)).sum

def orderedProduct (k p l q : Nat) : ℚ :=
  ((List.range (q+1)).map (fun i =>
    (q.choose i : ℚ) * (endpoint l - endpoint k)^(q-i) *
      (endpoint k)^(p+i+1) / (p+i+1:ℚ))).sum

def complement (d e : Direction) : ℚ :=
  let productInt := if d.1≤e.1 then orderedProduct d.1 d.2 e.1 e.2
                    else orderedProduct e.1 e.2 d.1 d.2
  productInt - ((List.range 23).map (fun (j : Nat) =>
    (2*(j:ℚ)+1) * legCoefficient d.1 d.2 j * legCoefficient e.1 e.2 j)).sum

def face (c h i : Nat) : ℚ :=
  if c%2=0 then (if i=0 then 1 else 0)
  else if i=0 then (h:ℚ)-center (c/2) else if i=1 then 1 else 0

def vertex (d : Direction) (deg sumBoxes sumShifts powers q : Nat) : ℚ :=
  if sumBoxes+sumShifts+d.1=20 ∧ deg+powers+q=d.2 then
    (-1:ℚ)^sumShifts * 40^powers * fact q / (2^(deg+powers) * fact (deg+powers+q))
  else 0

def two : List Nat := [0,1]

def truncated (cs : List Nat) (q : Nat) (d : Direction) : ℚ :=
  match cs with
  | [] => vertex d 0 0 0 0 q
  | [a] => (two.map (fun h => (two.map (fun i =>
      face a h i * vertex d 1 (a/2) h i q)).sum)).sum
  | [a,b] => (two.map (fun h => (two.map (fun l => (two.map (fun i =>
      (two.map (fun j => face a h i * face b l j *
        vertex d 2 (a/2+b/2) (h+l) (i+j) q)).sum)).sum)).sum)).sum
  | _ => 0

def part (left right : List Nat) (d : Direction) : ℚ :=
  let unit := (right.map (fun c => cm c 0)).prod
  let singles (k : Nat) := match right with
    | [a] => cm a k
    | [a,b] => cm a k*cm b 0+cm a 0*cm b k
    | _ => 0
  let pair := if right.length=2 then (right.map (fun c => cm c 1)).prod else 0
  let cf := unit/2-psi*singles 1+psi^2*(pair-singles 2/2)
  let ci := (unit-psi*singles 1)*psi/2
  cf*truncated left 0 d+ci*truncated left 1 d

def coeff (w : Word) (d : Direction) : ℚ :=
  match w with
  | .empty => part [] [] d
  | .one a => part [] [a] d - part [a] [] d
  | .two a b => part [] [a,b] d - part [a] [b] d - part [b] [a] d + part [a,b] [] d

def clippedEntry (u v : Word) : ℚ :=
  6*psi*(directions.map (fun d => coeff u d *
    (directions.map (fun e => complement d e * coeff v e)).sum)).sum

set_option maxRecDepth 12000
set_option maxHeartbeats 0
example : directions.length = 95 := by decide

example : coeff (.one 0) (19, 1) = (1 : ℚ)/4 := by decide +kernel
example : coeff (.two 1 1) (19, 1) = (-3200333333333332666666666667 : ℚ)/4608000000000000000000000000000 := by decide +kernel
example : coeff (.two 5 6) (17, 1) = (13275666666669501999999999889 : ℚ)/5120000000000000000000000000000 := by decide +kernel
example : complement (4, 3) (8, 2) = (115342238561145755335092999 : ℚ)/8881784197001252323389053344726562500 := by decide +kernel
end M40Clipped
