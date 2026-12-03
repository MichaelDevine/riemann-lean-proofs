/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramMatchingModel
open scoped BigOperators Nat
noncomputable section
namespace FortyBoxGram.Series
open Physical

def axial (left : Bool) (x : ℤ) : Exponents := if left then (x,0,0) else (0,x,0)
def shiftMass (b : ℤ) (r n : ℕ) : ℚ := ((r+n).factorial:ℚ)*qExp (-(b:ℚ)) n
def shiftJet (left : Bool) (b : ℤ) (r : ℕ) : Taylor :=
  PowerSeries.mk fun n => mono (axial left (-((r+n+1:ℕ):ℤ))) (shiftMass b r n)
def inCommon (r : ℕ) : Taylor := PowerSeries.C (mono (0,0,-((r+1:ℕ):ℤ)) (r.factorial:ℚ))
def inRight (r : ℕ) : Taylor := PowerSeries.C (mono (0,-((r+1:ℕ):ℤ),0) (r.factorial:ℚ))

theorem coeff_inv (left : Bool) (b : ℤ) (r n : ℕ) (hn : n≤4) :
    PowerSeries.coeff n (series (invShift left b (r+1))) =
      mono (axial left (-((r+n+1:ℕ):ℤ))) (((r+n).choose n:ℚ)*(-(b:ℚ))^n) := by
  let F := fun j : ℕ => term ⟨((r+j).choose j:ℚ)*(-(b:ℚ))^j,j,if left then -((r+j+1:ℕ):ℤ) else 0,
    if left then 0 else -((r+j+1:ℕ):ℤ),0⟩
  have e : series (invShift left b (r+1))=((List.range 5).map F).sum := by
    unfold series invShift
    rw [List.map_map]
    apply congrArg List.sum; apply List.map_congr_left; intro j _
    have e1 : r+1+j-1=r+j := by omega
    have e2 : r+1+j=r+j+1 := by omega
    simp only [Function.comp_apply,F,e2,Nat.add_sub_cancel]
  rw [e,←list_range,map_sum]
  have h (j : ℕ) : PowerSeries.coeff n (F j)=if n=j then
      mono (axial left (-((r+j+1:ℕ):ℤ))) (((r+j).choose j:ℚ)*(-(b:ℚ))^j) else 0 := by
    cases left <;> simp [F,term,key,axial,PowerSeries.coeff_monomial]
  simp only [h,Finset.sum_ite_eq,Finset.mem_range,show n<5 by omega,ite_true]

theorem scale_inv (left : Bool) (b : ℤ) (r : ℕ) :
    eq4 (PowerSeries.C (mono 0 (r.factorial:ℚ))*series (invShift left b (r+1))) (shiftJet left b r) := by
  intro n hn
  rw [PowerSeries.coeff_C_mul,coeff_inv left b r n hn,shiftJet,PowerSeries.coeff_mk,mono_mul,zero_add]
  congr 1
  have h : n≤r+n := by omega
  rw [Nat.cast_choose ℚ h,Nat.add_sub_cancel_right]
  dsimp only [shiftMass,qExp]
  have h0 : (r.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero r
  field_simp [h0] <;> ring

theorem scalar_atom (r : ℚ) (s u v : ℤ) : PowerSeries.C (mono 0 r)*series (atom 1 0 s u v)=
    PowerSeries.C (mono (s,u,v) r) := by
  rw [series_atom,PowerSeries.monomial_zero_eq_C,←map_mul,mono_mul,zero_add,mul_one]

theorem scalar_neg : PowerSeries.C (mono (0:Exponents) (-1))=-(1:Taylor) := by
  have h : mono (0:Exponents) (-1)=-(1:Laurent) := by
    apply eq_neg_of_add_eq_zero_left
    rw [AddMonoidAlgebra.one_def]
    change mono (0:Exponents) (-1)+mono 0 1=0
    rw [←mono_add]; norm_num [mono_zero]
  rw [h,map_neg,map_one]
end FortyBoxGram.Series
end
