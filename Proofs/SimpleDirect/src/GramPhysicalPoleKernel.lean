/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramConvolutionPoles
import GramBetaPhysical

open MeasureTheory Complex BHB.MTP
open scoped BigOperators Real
noncomputable section
namespace FortyBoxGram.Native

/-- On the differentiating subspace ν=w, both polynomial main-term
pulses are constant, hence the entire QQm residue kernel is affine. -/
theorem twoPulse_zero (a c : ℂ) (v : ℝ) :
    twoPulse a c 0 v = a+c+(a*c)*(v:ℂ) := by
  simp only [twoPulse,merge,pulse,wave,sub_zero,neg_zero,zero_mul,Complex.exp_zero,mul_one,cv,
    intervalIntegral.integral_const,sub_zero,Complex.real_smul]
  ring

theorem affine_three (a b c : ℂ) {v : ℝ} (hv : 0≤v) :
    Dker 0 (a+b) b c b v = a+c+a*c*(v:ℂ) ∧
    Dker (-a-b) (a+b) b c b v = -b+c+(-b)*c*(v:ℂ) ∧
    Dker (-b-c) (a+b) b c b v = a-b+a*(-b)*(v:ℂ) := by
  simpa only [zero_add,sub_zero,twoPulse_zero,sub_eq_add_neg,neg_zero,add_zero] using dker_at_poles a b c 0 hv

/-- Both beta integrals needed to act by the affine kernel on a
monomial derivative. The regularized j=1 endpoint is included. -/
theorem derivative_integrals (k : ℕ) {v : ℝ} (hv : 0≤v) :
    ((k:ℝ)+1) * (∫ t in (0:ℝ)..v, (v-t)^k) = v^(k+1) ∧
    ((k:ℝ)+1) * (∫ t in (0:ℝ)..v, t*(v-t)^k) = v^(k+2)/((k:ℝ)+2) := by
  have h0 := beta_int k 0 hv
  have h1 := beta_int k 1 hv
  simp only [pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,zero_add] at h0
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_mul] at h1
  rw [show 1+k+1 = k+2 by omega] at h1
  constructor
  · rw [h0,Nat.factorial_succ]
    push_cast
    field_simp
    <;> ring
  · rw [h1,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    field_simp
    <;> ring

end FortyBoxGram.Native
end
