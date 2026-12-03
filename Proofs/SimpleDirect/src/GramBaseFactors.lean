/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramNativePrimeFactors
open scoped BigOperators
noncomputable section
namespace FortyBoxGram.Series
open Physical

def scalar (q : ℚ) : Taylor := PowerSeries.C (mono 0 q)
def rInv : Taylor := PowerSeries.C (mono (0,-1,0) 1)

private theorem const_mon (n : ℕ) (a : Laurent) : PowerSeries.constantCoeff ((PowerSeries.monomial n) a) = if 0=n then a else 0 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff]
  exact PowerSeries.coeff_monomial 0 n a

theorem left_linear (b : ℤ) : series (linearShift true b)=leftJet (qL b) := by
  rw [linearShift,series_append,series_atom,series_atom]
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [leftJet,qL,PowerSeries.coeff_monomial,const_mon]
  | succ n => cases n <;> simp [leftJet,qL,PowerSeries.coeff_monomial,mono_zero]

theorem right_linear (a : ℤ) : series (linearShift false a)=rightJet (qL a) := by
  rw [linearShift,series_append,series_atom,series_atom]
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [rightJet,qL,PowerSeries.coeff_monomial,const_mon]
  | succ n => cases n <;> simp [rightJet,qL,PowerSeries.coeff_monomial,mono_zero]

theorem right_quadratic (a c : ℤ) :
    rInv*(series (linearShift false a)*series (linearShift false c))=rightJet (qR a c) := by
  simp only [rInv,linearShift,series_append,series_atom,←PowerSeries.monomial_zero_eq_C,
    mul_add,add_mul,PowerSeries.monomial_mul_monomial,mono_mul,zero_add,add_zero,one_mul,mul_one]
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [rightJet,qR,PowerSeries.coeff_monomial,const_mon,Prod.mk_add_mk] <;> norm_num
  | succ n => cases n with
    | zero => simp [rightJet,qR,PowerSeries.coeff_monomial,const_mon,Prod.mk_add_mk,mono_add,add_comm] <;> norm_num
    | succ n => cases n <;> simp [rightJet,qR,PowerSeries.coeff_monomial,const_mon,Prod.mk_add_mk,mono_zero] <;> norm_num

theorem pref_i (q : ℚ) : series (atom q 0 0 (-1) (-1))=scalar q*PowerSeries.C diagonal*rInv := by
  simp only [scalar,rInv,diagonal,series_atom,PowerSeries.monomial_zero_eq_C,←map_mul,mono_mul,zero_add,mul_one]
  rfl

theorem pref_j (q : ℚ) : series (atom q 0 0 0 (-1))=scalar q*PowerSeries.C diagonal := by
  simp only [scalar,diagonal,series_atom,PowerSeries.monomial_zero_eq_C,←map_mul,mono_mul,zero_add,mul_one]

theorem priced_scalar (m j : ℕ) (θ w : ℚ) (X : Laurent) : priced m j θ (mono 0 w*X)=w*priced m j θ X := by
  induction X using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [mul_add,map_add,hx,hy]
  | single e q =>
    change priced m j θ (mono 0 w*mono e q)=w*priced m j θ (mono e q)
    rw [mono_mul,zero_add,priced_mono,priced_mono]
    simp only [evalTerm]; split_ifs <;> ring

end FortyBoxGram.Series
end
