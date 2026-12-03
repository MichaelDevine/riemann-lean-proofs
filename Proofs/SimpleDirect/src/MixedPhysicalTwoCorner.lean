/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The two-dimensional sharp translated simplex in the forty-box mixed table. -/
import MixedPhysicalOneCorner
import FreePrimeIntegrals

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace FortyBoxPhysicalWords

def triangle (cut : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in 0..cut, ∫ y in 0..(cut-x), F x y

theorem real_simplex_two (i k j cut : ℕ) :
    triangle (cut:ℝ) (fun x y => ((((cut:ℝ)-x-y)/20)^j*y^k)*x^i)/40^2 =
      (M40Mixed.simplex 2 i k j cut:ℝ) := by
  by_cases hc : cut=0
  · subst cut; simp [triangle,M40Mixed.simplex]
  let B := FortyBoxMixedMoments.betaCoef
  have inner (x : ℝ) :
      (∫ y in 0..((cut:ℝ)-x), (((((cut:ℝ)-x)-y)/20)^j*y^k)*x^i) =
        (20^j:ℝ)⁻¹ * B k j * ((((cut:ℝ)-x)^(k+j+1))*x^i) := by
    have h (y : ℝ) : (((((cut:ℝ)-x)-y)/20)^j*y^k)*x^i =
      ((20^j:ℝ)⁻¹*x^i)*(((((cut:ℝ)-x)-y)^j)*y^k) := by rw [div_pow]; ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul,FortyBoxMixedMoments.beta_integral]
    dsimp [B,FortyBoxMixedMoments.betaCoef]
    ring
  unfold triangle
  simp_rw [inner]
  rw [intervalIntegral.integral_const_mul,FortyBoxMixedMoments.beta_integral]
  have hex : i+(k+j+1)+1=i+k+j+2 := by omega
  simp [B,FortyBoxMixedMoments.betaCoef,M40Mixed.simplex,hc,M40Mixed.fact,hex]
  have hf : ((k+j+1).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp [hf] <;> ring

end FortyBoxPhysicalWords
end
