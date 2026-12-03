/- Michael Devine <mike@circumjovial.com> · https://circumjovial.com
   Simple-zero certificate. Ordered internal prime marks in the reflected
   term with one or two free primes. The beta integral is from the
   eight-detector development. Apache-2.0. -/
import MixedBetaIntegral

noncomputable section
open MeasureTheory
namespace FortyBoxMixedMoments

def betaCoef (b c : ℕ) : ℝ :=
  ((b.factorial * c.factorial : ℕ) : ℝ) / ((b+c+1).factorial : ℝ)

theorem beta_comm (b c : ℕ) : betaCoef b c = betaCoef c b := by
  simp only [betaCoef, Nat.mul_comm b.factorial c.factorial, Nat.add_comm b c]

/-- On the two-free-prime simplex, either prime can carry the single mark. -/
theorem oneMark_slice (b : ℕ) (t : ℝ) :
    (1/2 : ℝ) * (∫ x in (0:ℝ)..t, x^b + (t-x)^b) = t^(b+1)/(b+1 : ℝ) := by
  have hleft : (∫ x in (0:ℝ)..t, x^b) = t^(b+1)/(b+1 : ℝ) := by
    rw [integral_pow]
    simp
  have hright : (∫ x in (0:ℝ)..t, (t-x)^b) = t^(b+1)/(b+1 : ℝ) := by
    have h := FortyBoxMixedMoments.beta_integral 0 b t
    simp only [pow_zero, mul_one, Nat.factorial_zero, one_mul, Nat.zero_add,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
    rw [h]
    have hb : (b.factorial : ℝ) ≠ 0 := by positivity
    have hb' : (b:ℝ)+1 ≠ 0 := by positivity
    field_simp
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), hleft, hright]
  ring

/-- Distinct ordered marks allow both assignments to the two free primes. -/
theorem twoMark_slice (b c : ℕ) (t : ℝ) :
    (1/2 : ℝ) * (∫ x in (0:ℝ)..t, (t-x)^c*x^b + (t-x)^b*x^c) =
      betaCoef b c * t^(b+c+1) := by
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    FortyBoxMixedMoments.beta_integral, FortyBoxMixedMoments.beta_integral]
  change (1/2:ℝ) * (betaCoef b c * _ + betaCoef c b * _) = _
  rw [beta_comm c b, Nat.add_comm c b]
  ring

/-- Combined coefficient from one-free and two-free simplex slices,
where the physical exponent is r+1. -/
theorem oneFree_weight (r : ℕ) (v t : ℝ) :
    (1-v-t/2)*t^(r+1) + (1/2 : ℝ) * (∫ x in (0:ℝ)..t, x^(r+1)+(t-x)^(r+1)) =
    (1-v)*t^(r+1) - (r:ℝ)/(2*((r:ℝ)+2)) * t^(r+2) := by
  rw [oneMark_slice]
  push_cast
  have hr : (r:ℝ)+2 ≠ 0 := by positivity
  have hr' : (r:ℝ)+1+1 ≠ 0 := by positivity
  rw [show t^(r+2)=t^(r+1)*t by ring]
  field_simp
  ring

end FortyBoxMixedMoments
end
