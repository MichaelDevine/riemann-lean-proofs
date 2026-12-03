/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Denominator-cleared signed structural kernels for the released ten-bin factors. -/
import FrontierAssembly
import FrontierSupports
namespace Frontier318
def denom : ℤ := 881789991182100000000000000
def intWeight (q:ℚ) : ℤ := ((denom:ℚ)*q/2000000000000).num
def intGram (u:Rows) (i j:ℕ) : ℤ := (u.map (fun r=>(r[i]?.getD 0)*(r[j]?.getD 0))).sum
abbrev IntBank := Vector (Vector ℤ 318) 318
def izero : IntBank := Vector.replicate 318 (Vector.replicate 318 0)
def icell (x : IntBank) (i j : N) := (x.get i).get j
def ibump (x : IntBank) (i j : N) (a : ℤ) : IntBank := x.set i ((x.get i).set j (icell x i j+a))
def iadd (g : ℤ) (x : IntBank) (t : Term) := ibump x (index t.2.1) (index t.2.2) (g*intWeight t.1)
def iexpand {α : Type} (cs : List α) (u : Rows) (emit : α → α → List Term) (x : IntBank) : IntBank :=
  let is:=List.finRange cs.length
  is.foldl (fun acc i=>is.foldl (fun a j=>(emit (cs.get i) (cs.get j)).foldl (iadd (intGram u i.val j.val)) a) acc) x
def iscatter (m : ℕ) (x : IntBank) (b : Block) : IntBank :=
  match b.shape with
  | .lf B => iexpand (lfColumns B) b.u (lfTerms m) x
  | .cut s => iexpand (cutColumns s) b.u cutTerms x
def ints (m : ℕ) (bs : List Block) := bs.foldl (iscatter m) izero
def iYBank := ints 1 yBlocks
def iZBank := ints 2 zBlocks
def symInt (x : IntBank) (i j : N) : ℤ := icell x i j+icell x j i
def yInt (i j : N) := symInt iYBank i j
def zInt (i j : N) := symInt iZBank i j

def integralTerm (t:Term) : Prop := (intWeight t.1:ℚ)=(denom:ℚ)*t.1/2000000000000
instance (t:Term) : Decidable (integralTerm t) := inferInstanceAs (Decidable (_=_))
def checkKernel := (List.range 3).all (fun m=>(List.range 10).all (fun a=>(List.range 10).all
  (fun b=>(kernelTerms m a b).all (fun t=>decide (integralTerm t)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkKernel_ok : checkKernel=true := by decide +kernel

theorem integral_lf (m:ℕ) (hm:m < 3) {B : Option ℕ} (p q : Column) (hp:p∈lfColumns B)
    (hq:q∈lfColumns B) (t:Term) (ht:t∈lfTerms m p q) : integralTerm t := by
  have h:=List.all_eq_true.mp checkKernel_ok m (List.mem_range.mpr hm)
  have h':=List.all_eq_true.mp h p.bin (List.mem_range.mpr (column_bound hp).1)
  have h'':=List.all_eq_true.mp h' q.bin (List.mem_range.mpr (column_bound hq).1)
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp ht
  exact of_decide_eq_true (List.all_eq_true.mp h'' k hk)

theorem integral_cut (p q:Pair) (t:Term) (ht:t∈cutTerms p q) : integralTerm t := by
  simp [cutTerms] at ht; subst t; norm_num [integralTerm,intWeight,denom]
end Frontier318
