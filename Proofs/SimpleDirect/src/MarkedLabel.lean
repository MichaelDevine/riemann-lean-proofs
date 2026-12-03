/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import MarkedCoefficientBridge
open scoped BigOperators
noncomputable section
namespace FortyBoxMarked

inductive Label
  | empty
  | one (r : ℕ)
  | two (r s : ℕ)

def Label.weight (label : Label) (L : ℝ) (k : ℕ) : ℝ :=
  match label with
  | .empty => 1
  | .one r => ∑ p ∈ k.primeFactors, (xp L p)^(r+1)
  | .two r s => twoMark L k r s

theorem Label.weight_unit (l : Label) {L θ : ℝ} {k : ℕ} (hL : 0 < L)
    (hk : 0 < k) (hc : Real.log k / L ≤ θ) (ht : θ ≤ 1) :
    0 ≤ l.weight L k ∧ l.weight L k ≤ 1 := by
  cases l with
  | empty => simp [Label.weight]
  | one r =>
    exact ⟨Finset.sum_nonneg (fun p hp => pow_nonneg (xp_nonneg hL hp) _),
      (oneMark_le hL hk hc ht r).trans ht⟩
  | two r s =>
    have hθ : 0 ≤ θ := (div_nonneg (Real.log_nonneg (by exact_mod_cast hk)) hL.le).trans hc
    refine ⟨?_, (twoMark_le hL hk hc ht r s).trans (pow_le_one₀ hθ ht)⟩
    unfold Label.weight twoMark
    exact Finset.sum_nonneg fun p hp => mul_nonneg (pow_nonneg (xp_nonneg hL hp) _)
      (Finset.sum_nonneg fun q hq => pow_nonneg (xp_nonneg hL (Finset.mem_of_mem_erase hq)) _)

end FortyBoxMarked
end
