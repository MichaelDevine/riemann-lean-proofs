/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Assembly of the exact rational structural matrices from the 22 active compressed factors. -/
import FrontierWordLookup
import Frontier318Data
namespace Frontier318
open FrontierWords
abbrev Rows := Array (Array Int)
abbrev Bank := Vector (Vector ℚ 318) 318
def emptyBank : Bank := Vector.replicate 318 (Vector.replicate 318 0)
def atCell (x : Bank) (i j : N) : ℚ := (x.get i).get j
def bump (x : Bank) (i j : N) (q : ℚ) : Bank := x.set i ((x.get i).set j (atCell x i j+q))
def addTerm (g : ℚ) (x : Bank) (t : Term) : Bank := bump x (index t.2.1) (index t.2.2) (g*t.1)
def coord (u : Rows) (r i : ℕ) : ℤ := (u[r]?.getD #[])[i]?.getD 0
def gram (u : Rows) (i j : ℕ) : ℚ :=
  (((u.map (fun r=>(r[i]?.getD 0)*(r[j]?.getD 0))).sum:ℤ):ℚ)/1000000000000

def expand {α : Type} (cs : List α) (u : Rows) (emit : α → α → List Term) (x : Bank) : Bank :=
  let is:=List.finRange cs.length
  is.foldl (fun acc i=>is.foldl (fun a j=>(emit (cs.get i) (cs.get j)).foldl (addTerm (gram u i.val j.val)) a) acc) x
inductive Shape
  | lf (B : Option ℕ)
  | cut (s : ℕ)
deriving Inhabited
structure Block where
  shape : Shape
  u : Rows

def scatter (m : ℕ) (x : Bank) (b : Block) : Bank :=
  match b.shape with
  | .lf B => expand (lfColumns B) b.u (lfTerms m) x
  | .cut s => expand (cutColumns s) b.u cutTerms x
def assemble (m : ℕ) (bs : List Block) := bs.foldl (scatter m) emptyBank
def symmBank (x : Bank) : Matrix N N ℚ := fun i j=>(atCell x i j+atCell x j i)/2

open Frontier318Data
def yBlocks : List Block := [
  ⟨.cut 2,u_VB3_2_Y⟩,⟨.cut 3,u_VB3_3_Y⟩,⟨.cut 4,u_VB3_4_Y⟩,⟨.cut 5,u_VB3_5_Y⟩,
  ⟨.cut 6,u_VB3_6_Y⟩,⟨.cut 7,u_VB3_7_Y⟩,⟨.cut 8,u_VB3_8_Y⟩]
def zBlocks : List Block := [
  ⟨.lf (some 1),u_FHLF_1_Z⟩,⟨.lf (some 2),u_FHLF_2_Z⟩,⟨.lf (some 3),u_FHLF_3_Z⟩,
  ⟨.lf (some 4),u_FHLF_4_Z⟩,⟨.lf (some 5),u_FHLF_5_Z⟩,⟨.lf none,u_LF2_Z⟩,
  ⟨.cut 1,u_VB3_1_Z⟩,⟨.cut 2,u_VB3_2_Z⟩,⟨.cut 3,u_VB3_3_Z⟩,⟨.cut 4,u_VB3_4_Z⟩,
  ⟨.cut 5,u_VB3_5_Z⟩,⟨.cut 6,u_VB3_6_Z⟩,⟨.cut 7,u_VB3_7_Z⟩,⟨.cut 8,u_VB3_8_Z⟩,⟨.cut 9,u_VB3_9_Z⟩]
def yBank := assemble 1 yBlocks
def zBank := assemble 2 zBlocks
def Y := symmBank yBank
def Z := symmBank zBank
end Frontier318
