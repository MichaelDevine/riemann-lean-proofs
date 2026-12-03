-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import Mathlib
import Zeta23.Statement.SeamClosed

/-!
# Counting zero indices at locations of multiplicity at most three

A zero of order three contributes three to both counts. A zero of order four
contributes four to the denominator and zero to the numerator. The finite
inequality below uses the actual multiplicity weights throughout. Its window
corollary specifies the analytic input required of a quadratic majorant.
-/
noncomputable section

open scoped BigOperators

namespace DevineMultiplicity

def window (lo hi : ℝ) : Finset ℂ := (Zeta23.zerosIn_finite lo hi).toFinset

def atMostThree (lo hi : ℝ) : ℕ :=
  ∑ z ∈ window lo hi, if Zeta23.zeroMult z ≤ 3 then Zeta23.zeroMult z else 0

def weightedSum (lo hi : ℝ) (q : ℂ → ℝ) : ℝ :=
  ∑ z ∈ window lo hi, (Zeta23.zeroMult z : ℝ) * q z

theorem count_eq (lo hi : ℝ) :
    (Zeta23.Ncount lo hi : ℝ) = ∑ z ∈ window lo hi, (Zeta23.zeroMult z : ℝ) := by
  unfold Zeta23.Ncount window
  rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite lo hi), Nat.cast_sum]

/-- Downward error δ on the high-multiplicity stratum costs at most δ times the total mass. -/
theorem finite_separation {lo hi a b δ : ℝ} {q : ℂ → ℝ} (hδ : 0 ≤ δ)
    (hgood : ∀ z ∈ window lo hi, Zeta23.zeroMult z ≤ 3 → a ≤ q z)
    (hbad : ∀ z ∈ window lo hi, 4 ≤ Zeta23.zeroMult z → b - δ ≤ q z) :
    b * (Zeta23.Ncount lo hi : ℝ) - (b-a) * (atMostThree lo hi : ℝ) ≤
      weightedSum lo hi q + δ * (Zeta23.Ncount lo hi : ℝ) := by
  classical
  rw [count_eq]
  unfold atMostThree weightedSum
  rw [Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  have hm : (0 : ℝ) ≤ Zeta23.zeroMult z := Nat.cast_nonneg _
  by_cases h : Zeta23.zeroMult z ≤ 3
  · simp only [if_pos h]
    nlinarith only [mul_nonneg hm (sub_nonneg.mpr (hgood z hz h)), mul_nonneg hδ hm]
  · simp only [if_neg h, Nat.cast_zero, mul_zero, sub_zero]
    have h4 : 4 ≤ Zeta23.zeroMult z := by omega
    nlinarith only [mul_nonneg hm (sub_nonneg.mpr (hbad z hz h4))]

/-- Apply finite separation to a family of windows with a vanishing error.
The mean upper estimate uses an unnormalized sum, so empty windows cause no division. -/
theorem window_bound_of_moments {l u : ℝ → ℝ} {q : ℝ → ℂ → ℝ} {a b E : ℝ}
    (hab : a < b)
    (hmom : ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      weightedSum (l T) (u T) (q T) ≤ (E+δ) * (Zeta23.Ncount (l T) (u T) : ℝ) ∧
      (∀ z ∈ window (l T) (u T), Zeta23.zeroMult z ≤ 3 → a ≤ q T z) ∧
      (∀ z ∈ window (l T) (u T), 4 ≤ Zeta23.zeroMult z → b-δ ≤ q T z)) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ((b-E)/(b-a)-ε) * (Zeta23.Ncount (l T) (u T) : ℝ) ≤ atMostThree (l T) (u T) := by
  intro ε hε
  have hgap := sub_pos.mpr hab
  have hδ : 0 < ε * (b-a) / 2 := by positivity
  obtain ⟨T₀, hT₀⟩ := hmom _ hδ
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨hu, hg, hh⟩ := hT₀ T hT
  have hs := finite_separation hδ.le hg hh
  apply (le_of_mul_le_mul_left ?_ hgap : _)
  field_simp [ne_of_gt hgap]
  nlinarith only [hu, hs]

end DevineMultiplicity
