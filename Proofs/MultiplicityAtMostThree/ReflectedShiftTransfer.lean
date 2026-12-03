-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

noncomputable section

namespace ZeroMultiplicity.Reflected

open Metric Set
open scoped Topology

/-- A uniform bound on the shifted contour remainder in the original shift variable
gives the expected error in every fixed-order derivative. -/
theorem cauchy_shift_error {L C : ℝ} (hL : 0 < L) {E : ℂ → ℂ} (j : ℕ)
    (hE : DiffContOnCl ℂ E (ball 0 (1 / (16 * L))))
    (hbound : ∀ z ∈ sphere (0 : ℂ) (1 / (16 * L)), ‖E z‖ ≤ C) :
    ‖iteratedDeriv j E 0‖ ≤ (j.factorial : ℝ) * C * (16 * L) ^ j := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (show 0 < 1 / (16 * L) by positivity) hE hbound
  rwa [one_div, inv_pow, div_inv_eq_mul] at h

/-- Subtracting the uniform shifted main term before differentiating bounds the error
in the two actual derivatives, including the dyadic error by endpoint subtraction. -/
theorem cauchy_shift_difference {L C : ℝ} (hL : 0 < L) {F G : ℂ → ℂ} (j : ℕ)
    (hF : ContDiffAt ℂ j F 0) (hG : ContDiffAt ℂ j G 0)
    (hE : DiffContOnCl ℂ (F - G) (ball 0 (1 / (16 * L))))
    (hbound : ∀ z ∈ sphere (0 : ℂ) (1 / (16 * L)), ‖F z - G z‖ ≤ C) :
    ‖iteratedDeriv j F 0 - iteratedDeriv j G 0‖ ≤
      (j.factorial : ℝ) * C * (16 * L) ^ j := by
  rw [← iteratedDeriv_sub hF hG]
  exact cauchy_shift_error hL j hE hbound

/-- Dyadic endpoint subtraction for an absolute-error estimate. -/
theorem dyadic_subtract {v₂ v₁ m₂ m₁ : ℂ} {e₂ e₁ : ℝ}
    (h₂ : ‖v₂ - m₂‖ ≤ e₂) (h₁ : ‖v₁ - m₁‖ ≤ e₁) :
    ‖(v₂ - v₁) - (m₂ - m₁)‖ ≤ e₂ + e₁ := by
  calc
    _ = ‖(v₂ - m₂) - (v₁ - m₁)‖ := by congr 1; ring
    _ ≤ ‖v₂ - m₂‖ + ‖v₁ - m₁‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add h₂ h₁

end ZeroMultiplicity.Reflected
