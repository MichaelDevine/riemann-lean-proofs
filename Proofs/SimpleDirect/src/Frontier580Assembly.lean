/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The 580 by 580 rational bank of the degree-four certificate and the assembly of the structural
   matrices from localizer blocks. Degree-four companion of `FrontierAssembly`, without the
   witness data: the scatter takes the Gram weights as a function, so any integer scale of the
   factor rows is covered; `gramAt D u` is the Gram matrix of the integer rows `u` divided by `D`.
   Blocks: `.lf4 (some B)` is FHLF2 with parameter `B`, `.lf4 none` is LF3, `.cut4 s` is VB4. -/
import Frontier580Supports
open FrontierWords
namespace Frontier580
open Frontier318 (RawWord Pair Term Column lfTerms cutTerms)

abbrev Rows := Array (Array Int)
abbrev Bank4 := Vector (Vector ℚ 580) 580
def emptyBank4 : Bank4 := Vector.replicate 580 (Vector.replicate 580 0)
def atCell4 (x : Bank4) (i j : N4) : ℚ := (x.get i).get j
def bump4 (x : Bank4) (i j : N4) (q : ℚ) : Bank4 := x.set i ((x.get i).set j (atCell4 x i j+q))
def addTerm4 (g : ℚ) (x : Bank4) (t : Term) : Bank4 := bump4 x (index4 t.2.1) (index4 t.2.2) (g*t.1)
def coord (u : Rows) (r i : ℕ) : ℤ := (u[r]?.getD #[])[i]?.getD 0

/-- Gram matrix of the integer rows `u` at scale `D`: entry `(i,j)` is `∑ r, u r i * u r j / D²`. -/
def gramAt (D : ℕ) (u : Rows) (i j : ℕ) : ℚ :=
  (((u.map (fun r=>(r[i]?.getD 0)*(r[j]?.getD 0))).sum:ℤ):ℚ)/((D:ℚ)*(D:ℚ))

/-- Scatter of a column family with Gram weights `g` and emitted terms `emit`. -/
def expandG4 {α : Type} (cs : List α) (g : ℕ → ℕ → ℚ) (emit : α → α → List Term) (x : Bank4) : Bank4 :=
  let is:=List.finRange cs.length
  is.foldl (fun acc i=>is.foldl (fun a j=>(emit (cs.get i) (cs.get j)).foldl (addTerm4 (g i.val j.val)) a) acc) x

/-- The exact analogue of `Frontier318.gram` and `Frontier318.expand` (rows at scale one million). -/
def gram4 (u : Rows) (i j : ℕ) : ℚ := gramAt 1000000 u i j
def expand4 {α : Type} (cs : List α) (u : Rows) (emit : α → α → List Term) (x : Bank4) : Bank4 :=
  expandG4 cs (gram4 u) emit x

def symmBank4 (x : Bank4) : Matrix N4 N4 ℚ := fun i j=>(atCell4 x i j+atCell4 x j i)/2

inductive Shape4
  | lf4 (B : Option ℕ)
  | cut4 (s : ℕ)
deriving Inhabited
structure Block4 where
  shape : Shape4
  u : Rows

/-- Scatter one block at row scale `D` with centering multiplicity `m`. -/
def scatter4 (D m : ℕ) (x : Bank4) (b : Block4) : Bank4 :=
  match b.shape with
  | .lf4 B => expandG4 (lfColumns4 B) (gramAt D b.u) (lfTerms m) x
  | .cut4 s => expandG4 (cut4Columns s) (gramAt D b.u) cutTerms x
def assemble4 (D m : ℕ) (bs : List Block4) := bs.foldl (scatter4 D m) emptyBank4

def admissibleBlock4 (b : Block4) : Bool := match b.shape with
  | .lf4 B => decide (B.getD 10 ≤ 10)
  | .cut4 s => decide (s ≤ 10)
end Frontier580
