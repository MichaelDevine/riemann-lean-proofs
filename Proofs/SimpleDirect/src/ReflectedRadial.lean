/- Michael Devine <mike@circumjovial.com> · https://circumjovial.com
   Two free prime logarithms in a marked reflected moment. The radial
   reduction applies to every continuous cutoff supported below θ and
   works at the physical boundary. -/
import FreePrimeIntegrals
import MarkedBoundedPhysical

noncomputable section
open MeasureTheory
namespace FortyBoxMixedMoments

/-- A continuous radial integrand on the free-prime triangle has precisely
the beta coefficient occurring in the mixed rational table. -/
theorem triangleRadial (b c : ℕ) (g : ℝ → ℝ) (hg : Continuous g)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    (∫ x in 0..θ, ∫ t in x..θ, g t * ((t-x)^c*x^b)) =
      betaCoef b c * ∫ t in 0..θ, g t * t^(b+c+1) := by
  let F : ℝ → ℝ → ℂ := fun x t => (g t * ((t-x)^c*x^b) : ℝ)
  have hc : Continuous (Function.uncurry F) := by
    change Continuous (fun z : ℝ × ℝ => ((g z.2 * ((z.2-z.1)^c*z.1^b) : ℝ) : ℂ))
    fun_prop
  have tri := BHB.MTP.MV.integral_triangle_swap hc hθ
  simp only [F, intervalIntegral.integral_ofReal] at tri
  have realTri := Complex.ofReal_injective tri
  rw [← realTri, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  change (∫ x in 0..t, g t * ((t-x)^c*x^b)) = betaCoef b c * (g t * t^(b+c+1))
  rw [intervalIntegral.integral_const_mul, FortyBoxMixedMoments.beta_integral b c t]
  unfold betaCoef
  ring

/-- If the radial cutoff vanishes beyond θ, both free coordinates may be
integrated on the full square instead of its clipped triangle. -/
theorem squareRadial (b c : ℕ) (g : ℝ → ℝ) (hg : Continuous g)
    {θ : ℝ} (hθ : 0 ≤ θ) (hg0 : ∀ t, θ ≤ t → g t = 0) :
    (∫ x in 0..θ, ∫ y in 0..θ, g (x+y) * (y^c*x^b)) =
      betaCoef b c * ∫ t in 0..θ, g t * t^(b+c+1) := by
  rw [← triangleRadial b c g hg hθ]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hθ] at hx
  let f : ℝ → ℝ := fun t => g t * ((t-x)^c*x^b)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have et : (fun y => g (x+y) * (y^c*x^b)) = fun y => f (x+y) := by
    funext y
    simp [f]
  rw [et, intervalIntegral.integral_comp_add_left f x, add_zero,
    ← intervalIntegral.integral_add_adjacent_intervals (b := θ) (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
  have htail : (∫ t in θ..(x+θ), f t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => ?_),
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le (by linarith [hx.1])] at ht
    simp [f, hg0 t ht.1]
  rw [htail, add_zero]

#print axioms squareRadial
end FortyBoxMixedMoments
end
