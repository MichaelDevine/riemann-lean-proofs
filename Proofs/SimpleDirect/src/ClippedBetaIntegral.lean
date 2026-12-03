/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Verbatim proof of T2Simple8.beta_integral from the accepted Devine eight-detector
certificate, PolyIntegrals.lean, lines 606–671, with a distinct theorem name.
A mathlib-only import permits the two accepted proof foundations to coexist.
-/
import Mathlib
noncomputable section
open MeasureTheory Real
namespace FortyBoxSpline
set_option maxHeartbeats 0 in
theorem taper_beta_integral (a b : ℕ) (r : ℝ) :
    ∫ t in (0 : ℝ)..r, (r - t) ^ b * t ^ a =
      ((a.factorial * b.factorial : ℕ) : ℝ) / ((a + b + 1).factorial : ℝ) * r ^ (a + b + 1) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, mul_one, add_zero]
    rw [integral_pow, zero_pow (Nat.succ_ne_zero a), sub_zero, Nat.factorial_succ]
    have hne : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne, ha1]
  | succ b ih =>
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r,
        HasDerivAt (fun x : ℝ => (r - x) ^ (b + 1) * x ^ (a + 1))
          (-((b + 1 : ℝ) * (r - t) ^ b * t ^ (a + 1)) +
            (r - t) ^ (b + 1) * ((a + 1 : ℝ) * t ^ a)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (r - x) ^ (b + 1))
          (((b + 1 : ℕ) : ℝ) * (r - t) ^ b * (-1)) t := by
        have hsub : HasDerivAt (fun x : ℝ => r - x) (-1) t := by
          have h : HasDerivAt (fun x : ℝ => r - x) (0 - 1) t :=
            (hasDerivAt_const t r).sub (hasDerivAt_id t)
          rwa [zero_sub] at h
        exact hsub.pow (b + 1)
      have h2 : HasDerivAt (fun x : ℝ => x ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * t ^ a) t :=
        hasDerivAt_pow (a + 1) t
      refine (h1.mul h2).congr_deriv ?_
      push_cast; ring
    have hcont1 : Continuous (fun t : ℝ => -((b + 1 : ℝ) * (r - t) ^ b * t ^ (a + 1))) := by fun_prop
    have hcont2 : Continuous (fun t : ℝ => (r - t) ^ (b + 1) * ((a + 1 : ℝ) * t ^ a)) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont1.add hcont2).intervalIntegrable 0 r)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero, sub_zero] at hftc
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable 0 r) (hcont2.intervalIntegrable 0 r)] at hftc
    have hi1 : ∫ t in (0 : ℝ)..r, -((b + 1 : ℝ) * (r - t) ^ b * t ^ (a + 1)) =
        -((b + 1 : ℝ) * ∫ t in (0 : ℝ)..r, (r - t) ^ b * t ^ (a + 1)) := by
      have heq : (fun t : ℝ => -((b + 1 : ℝ) * (r - t) ^ b * t ^ (a + 1))) =
          fun t => (-(b + 1 : ℝ)) * ((r - t) ^ b * t ^ (a + 1)) := by funext t; ring
      rw [heq, intervalIntegral.integral_const_mul]; ring
    have hi2 : ∫ t in (0 : ℝ)..r, (r - t) ^ (b + 1) * ((a + 1 : ℝ) * t ^ a) =
        (a + 1 : ℝ) * ∫ t in (0 : ℝ)..r, (r - t) ^ (b + 1) * t ^ a := by
      have heq : (fun t : ℝ => (r - t) ^ (b + 1) * ((a + 1 : ℝ) * t ^ a)) =
          fun t => (a + 1 : ℝ) * ((r - t) ^ (b + 1) * t ^ a) := by funext t; ring
      rw [heq, intervalIntegral.integral_const_mul]
    rw [hi1, hi2, ih (a + 1)] at hftc
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have hfac_eq : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hfac_eq] at hftc
    have hstep : (a + 1 : ℝ) * ∫ t in (0 : ℝ)..r, (r - t) ^ (b + 1) * t ^ a =
        (b + 1 : ℝ) * ((((a + 1).factorial * b.factorial : ℕ) : ℝ) /
          ((a + (b + 1) + 1).factorial : ℝ) * r ^ (a + (b + 1) + 1)) := by linarith
    have hnum : (b + 1 : ℝ) * (((a + 1).factorial * b.factorial : ℕ) : ℝ) =
        (a + 1 : ℝ) * ((a.factorial * (b + 1).factorial : ℕ) : ℝ) := by
      simp only [Nat.factorial_succ]; push_cast; ring
    have hgoal : (a + 1 : ℝ) * ∫ t in (0 : ℝ)..r, (r - t) ^ (b + 1) * t ^ a =
        (a + 1 : ℝ) * (((a.factorial * (b + 1).factorial : ℕ) : ℝ) /
          ((a + (b + 1) + 1).factorial : ℝ) * r ^ (a + (b + 1) + 1)) := by
      rw [hstep]
      calc (b + 1 : ℝ) * ((((a + 1).factorial * b.factorial : ℕ) : ℝ) /
              ((a + (b + 1) + 1).factorial : ℝ) * r ^ (a + (b + 1) + 1))
          = ((b + 1 : ℝ) * (((a + 1).factorial * b.factorial : ℕ) : ℝ)) /
              ((a + (b + 1) + 1).factorial : ℝ) * r ^ (a + (b + 1) + 1) := by ring
        _ = ((a + 1 : ℝ) * ((a.factorial * (b + 1).factorial : ℕ) : ℝ)) /
              ((a + (b + 1) + 1).factorial : ℝ) * r ^ (a + (b + 1) + 1) := by rw [hnum]
        _ = _ := by ring
    exact mul_left_cancel₀ ha1 hgoal

end FortyBoxSpline
end
