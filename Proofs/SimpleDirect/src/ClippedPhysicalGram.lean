/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Reduction of the published Bui-Heath-Brown Gram on polynomial taper slopes.
The arithmetic theorem is credited in the imported Knausgård development.
-/
import PublicLayer042
noncomputable section
open MeasureTheory
namespace FortyBoxSpline
open Polynomial

theorem deriv_endpoint (P : Polynomial ℝ) :
    (∫ x in (0:ℝ)..1, P.derivative.eval x) = P.eval 1 - P.eval 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => P.eval x) (f' := fun x : ℝ => P.derivative.eval x)
    (a := 0) (b := 1)
  · exact fun x _ => P.hasDerivAt x
  · exact P.derivative.continuous.intervalIntegrable 0 1

theorem primitive_integral (P : Polynomial ℝ) :
    (∫ x in (0:ℝ)..1, P.eval x) = P.eval 1 -
      ∫ x in (0:ℝ)..1, x*P.derivative.eval x := by
  have h := deriv_endpoint (X*P)
  simp only [derivative_mul,derivative_X,one_mul,eval_add,eval_mul,eval_X,
    zero_mul,sub_zero] at h
  have hc : Continuous (fun x : ℝ => x*P.derivative.eval x) := by fun_prop
  rw [intervalIntegral.integral_add (P.continuous.intervalIntegrable 0 1)
    (hc.intervalIntegrable 0 1)] at h
  linarith

theorem mean_from_slope (P : Polynomial ℝ) (h0 : P.eval 0 = 0) (θ : ℝ) :
    Distinct67.mP P θ =
      (1/2+θ)*(∫ x in (0:ℝ)..1, P.derivative.eval x) -
        θ*(∫ x in (0:ℝ)..1, x*P.derivative.eval x) := by
  rw [Distinct67.mP,primitive_integral,deriv_endpoint,h0]
  ring

/-- For a slope orthogonal to 1 and x the exact arithmetic Gram has only
the derivative integral. No upper bound on the polynomial degree is needed. -/
theorem gram_high_left (rh : RiemannHypothesis) (w : BHB.Weight)
    (P R : Polynomial ℝ) (hP : P.eval 0 = 0) (hR : R.eval 0 = 0)
    (m0 : (∫ x in (0:ℝ)..1, P.derivative.eval x) = 0)
    (m1 : (∫ x in (0:ℝ)..1, x*P.derivative.eval x) = 0)
    {θ : ℝ} (hθ : 0<θ) (hband : θ<1/2) :
    Distinct67.MomentLimit w.toHeightWeight
      (fun T z => (Distinct67.detector P θ T z * star (Distinct67.detector R θ T z)).re)
      (θ⁻¹*(∫ x in (0:ℝ)..1, P.derivative.eval x*R.derivative.eval x)/12) := by
  have h1 := deriv_endpoint P
  rw [m0,hP,sub_zero] at h1
  have h := Distinct67.detector_gram rh w P R hP hR hθ hband
  simpa [Distinct67.Dgram,mean_from_slope P hP,m0,m1,h1.symm] using h

end FortyBoxSpline
end
