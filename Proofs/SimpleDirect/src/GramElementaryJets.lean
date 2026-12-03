/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramShapeCoefficient
import GramGroupedBeta
import GramCubicRayAlgebra
open MeasureTheory Complex BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open Native

def coeffExp (a : ℂ) (n : ℕ) : ℂ := a^n/(n ! :ℂ)
def coeffI (a b c : ℂ) (n : ℕ) (role : PrimeRole) : ℂ :=
  match role with
  | .shared => if n=0 then 1 else 0
  | .bothFree => 0
  | .freeLeft => -coeffExp (-b) n
  | .freeRight => (if n=0 then 1 else 0)-coeffExp (-a) n-coeffExp (-c) n
def coeffJ (a b : ℂ) (n : ℕ) (role : PrimeRole) : ℂ :=
  match role with
  | .shared => if n=0 then 1 else 0
  | .bothFree => 0
  | .freeLeft => -coeffExp (-a) n
  | .freeRight => -coeffExp (-b) n

private theorem cc_scaled_exp {τ : ℝ} (hτ : 0<τ) (n : ℕ) (a x : ℂ) :
    cc τ n (fun z => exp (-(a*z)*x))=coeffExp (-a) n*x^n := by
  have he (z : ℂ) : -(a*z)*x=((-a)*x)*z := by ring
  simp only [he,cc_exp hτ,coeffExp,mul_pow]
  ring

theorem expPulse_i {τ : ℝ} (hτ : 0<τ) (n : ℕ) (a b c : ℂ) (role : PrimeRole) (x : ℝ) :
    cc τ n (fun z => iPulse (a*z) (b*z) (c*z) role x) = coeffI a b c n role*(x:ℂ)^n := by
  have pos (v : ℂ) := cc_scaled_exp hτ n v (x:ℂ)
  cases role
  case shared => simp only [iPulse,localLimit,coeffI,cc_const hτ]; split_ifs with hn <;> simp [*]
  case bothFree => simp [iPulse,localLimit,coeffI,cc_const hτ]
  case freeLeft => simp only [iPulse,localLimit,coeffI,←neg_one_mul (exp _),cc_const_mul,pos]; ring
  case freeRight =>
    simp only [iPulse,localLimit,coeffI]
    rw [cc_sub hτ n (by fun_prop) (by fun_prop),cc_sub hτ n (by fun_prop) (by fun_prop),cc_const hτ,pos,pos]
    split_ifs with hn <;> simp [*] <;> ring

theorem expPulse_j {τ : ℝ} (hτ : 0<τ) (n : ℕ) (a b : ℂ) (role : PrimeRole) (x : ℝ) :
    cc τ n (fun z => jPulse (a*z) (b*z) role x) = coeffJ a b n role*(x:ℂ)^n := by
  have pos (v : ℂ) := cc_scaled_exp hτ n v (x:ℂ)
  cases role
  case shared => simp only [jPulse,localLimit,coeffJ,cc_const hτ]; split_ifs with hn <;> simp [*]
  case bothFree => simp [jPulse,localLimit,coeffJ,cc_const hτ]
  case freeLeft => simp only [jPulse,localLimit,coeffJ,←neg_one_mul (exp _),cc_const_mul,pos]; ring
  case freeRight => simp only [jPulse,localLimit,coeffJ,←neg_one_mul (exp _),cc_const_mul,pos]; ring

/-- Pairing a degree r prime weight with the nth shift coefficient
converts its integrated factorial into the binomial in invShift. -/
theorem weighted_exp_factor (r n : ℕ) (b : ℤ) :
    (((r+n) ! :ℂ)*coeffExp (-(b:ℂ)) n)=
      (r ! :ℂ)*(((r+1+n-1).choose n:ℂ)*(-(b:ℂ))^n) := by
  have h : r+1+n-1=r+n := by omega
  rw [h,Nat.cast_choose ℂ (by omega : n≤r+n),Nat.add_sub_cancel_right]
  unfold coeffExp
  have h0 : (r ! :ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero r
  field_simp [h0] <;> ring
end FortyBoxGram.Physical
end
