/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Exact high-slope Gram for zero-at-zero polynomial trial tapers.
-/
import ClippedPolynomialProvider

noncomputable section
open MeasureTheory Polynomial
open scoped Polynomial
namespace FortyBoxSpline
open FortyBoxClipped Distinct67

private theorem leg0 : legSlope 0 = restrictUnit (fun _ => (1:ℝ)) continuous_const := by
  ext x
  change (legPoly 0).eval (x:ℝ) = 1
  norm_num [legPoly_eval,legFun,legA,List.range_succ]

private theorem leg1 : legSlope 1 = restrictUnit (fun x : ℝ => 2*x-1) (by fun_prop) := by
  ext x
  change (legPoly 1).eval (x:ℝ) = 2*(x:ℝ)-1
  norm_num [legPoly_eval,legFun,legA,List.range_succ] <;> ring

theorem high_low_moments (P : ℝ[X])
    (high : ∀ j : ℕ, j<23 → against (legSlope j) (taperGradient P)=0) :
    (∫ x in (0:ℝ)..1, P.derivative.eval x) = 0 ∧
    (∫ x in (0:ℝ)..1, x*P.derivative.eval x) = 0 := by
  have eP : taperGradient P = restrictUnit P.derivative.eval P.derivative.continuous := rfl
  have hzero := high 0 (by decide)
  rw [leg0,eP,against_restrict] at hzero
  have hzero' : (∫ x in (0:ℝ)..1, P.derivative.eval x) = 0 := by
    simpa [pairing] using hzero
  have hone := high 1 (by decide)
  rw [leg1,eP,against_restrict] at hone
  change (∫ x in (0:ℝ)..1, P.derivative.eval x*(2*x-1))=0 at hone
  have eq (x : ℝ) : P.derivative.eval x*(2*x-1)=2*(x*P.derivative.eval x)-P.derivative.eval x := by ring
  simp_rw [eq] at hone
  have hc : Continuous (fun x : ℝ => 2*(x*P.derivative.eval x)) := by fun_prop
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 1)
    (P.derivative.continuous.intervalIntegrable 0 1), intervalIntegral.integral_const_mul,hzero'] at hone
  exact ⟨hzero',by linarith⟩

theorem high_polynomial_gram (rh : RiemannHypothesis) (w : BHB.Weight)
    (P R : ℝ[X]) (hP : P.eval 0=0) (hR : R.eval 0=0)
    (high : ∀ j : ℕ, j<23 → against (legSlope j) (taperGradient P)=0)
    {θ : ℝ} (ht : 0<θ) (hb : θ<1/2) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (detector R θ T z)).re)
      (θ⁻¹*against (taperGradient R) (taperGradient P)/12) := by
  obtain ⟨h₀,h₁⟩ := high_low_moments P high
  change MomentLimit w.toHeightWeight _ (θ⁻¹*against
    (restrictUnit R.derivative.eval R.derivative.continuous)
    (restrictUnit P.derivative.eval P.derivative.continuous)/12)
  rw [against_restrict]
  exact gram_high_left rh w P R hP hR h₀ h₁ ht hb

theorem native_high_gram (rh : RiemannHypothesis) (w : BHB.Weight)
    (P R : ℝ[X]) (hP : P.eval 0=0) (hR : R.eval 0=0)
    (high : ∀ j : ℕ, j<23 → against (legSlope j) (taperGradient P)=0) :
    MomentLimit w.toHeightWeight (fun T z =>
      (detector P (M40Mixed.θ:ℝ) T z * star (detector R (M40Mixed.θ:ℝ) T z)).re)
      (against (taperGradient R) (taperGradient P)/(6*(M40Ordinary.psi:ℝ))) := by
  have ht : (0:ℝ) < (M40Mixed.θ:ℝ) := by norm_num [M40Mixed.θ,M40Ordinary.psi]
  have hb : (M40Mixed.θ:ℝ)<1/2 := by norm_num [M40Mixed.θ,M40Ordinary.psi]
  have H := high_polynomial_gram rh w P R hP hR high ht hb
  convert H using 1 <;> norm_num [M40Mixed.θ,M40Ordinary.psi] <;> ring

end FortyBoxSpline
end
