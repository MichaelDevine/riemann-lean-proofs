/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Denominator-cleared signed structural kernels for the degree-four blocks.
   Degree-four companion of `FrontierIntAssembly`. The integer weight of a rational coefficient is
   `intWeight q = (weightScale * q).num` with `weightScale = 440894995591050`, the same integers as
   in the degree-three proof; it does not depend on the scale `D` of the factor rows. The integer
   bank of a block list equals the rational bank times `denom4 D / 2`, where
   `denom4 D = 2 * weightScale * D²` (see `Frontier580IntBridge`). -/
import Frontier580Assembly
namespace Frontier580
open FrontierWords
open Frontier318 (RawWord Pair Term Column lfTerms cutTerms kernelTerms)

def weightScale : ℤ := 440894995591050
def denom4 (D : ℕ) : ℤ := 2*weightScale*((D:ℤ)*(D:ℤ))
def intWeight (q:ℚ) : ℤ := ((weightScale:ℚ)*q).num
def intGram (u:Rows) (i j:ℕ) : ℤ := (u.map (fun r=>(r[i]?.getD 0)*(r[j]?.getD 0))).sum
abbrev IntBank4 := Vector (Vector ℤ 580) 580
def izero4 : IntBank4 := Vector.replicate 580 (Vector.replicate 580 0)
def icell4 (x : IntBank4) (i j : N4) := (x.get i).get j
def ibump4 (x : IntBank4) (i j : N4) (a : ℤ) : IntBank4 := x.set i ((x.get i).set j (icell4 x i j+a))
def iadd4 (g : ℤ) (x : IntBank4) (t : Term) := ibump4 x (index4 t.2.1) (index4 t.2.2) (g*intWeight t.1)
def iexpand4 {α : Type} (cs : List α) (u : Rows) (emit : α → α → List Term) (x : IntBank4) : IntBank4 :=
  let is:=List.finRange cs.length
  is.foldl (fun acc i=>is.foldl (fun a j=>(emit (cs.get i) (cs.get j)).foldl (iadd4 (intGram u i.val j.val)) a) acc) x
def iscatter4 (m : ℕ) (x : IntBank4) (b : Block4) : IntBank4 :=
  match b.shape with
  | .lf4 B => iexpand4 (lfColumns4 B) b.u (lfTerms m) x
  | .cut4 s => iexpand4 (cut4Columns s) b.u cutTerms x
def ints4 (m : ℕ) (bs : List Block4) := bs.foldl (iscatter4 m) izero4
def symInt4 (x : IntBank4) (i j : N4) : ℤ := icell4 x i j+icell4 x j i

def integralTerm (t:Term) : Prop := (intWeight t.1:ℚ)=(weightScale:ℚ)*t.1
instance (t:Term) : Decidable (integralTerm t) := inferInstanceAs (Decidable (_=_))
def checkKernel := (List.range 3).all (fun m=>(List.range 10).all (fun a=>(List.range 10).all
  (fun b=>(kernelTerms m a b).all (fun t=>decide (integralTerm t)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem checkKernel_ok : checkKernel=true := by decide +kernel

theorem integral_lf4 (m:ℕ) (hm:m < 3) {B : Option ℕ} (p q : Column) (hp:p∈lfColumns4 B)
    (hq:q∈lfColumns4 B) (t:Term) (ht:t∈lfTerms m p q) : integralTerm t := by
  have h:=List.all_eq_true.mp checkKernel_ok m (List.mem_range.mpr hm)
  have h':=List.all_eq_true.mp h p.bin (List.mem_range.mpr (column_bound4 hp).1)
  have h'':=List.all_eq_true.mp h' q.bin (List.mem_range.mpr (column_bound4 hq).1)
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp ht
  exact of_decide_eq_true (List.all_eq_true.mp h'' k hk)

theorem integral_cut4 (p q:Pair) (t:Term) (ht:t∈cutTerms p q) : integralTerm t := by
  simp [cutTerms] at ht; subst t; norm_num [integralTerm,intWeight,weightScale]

theorem intWeight_one : intWeight 1=weightScale := by norm_num [intWeight,weightScale]

#print axioms checkKernel_ok
#print axioms integral_lf4
end Frontier580
