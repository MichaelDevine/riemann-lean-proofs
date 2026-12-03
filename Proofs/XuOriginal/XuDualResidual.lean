-- Michael Devine | mike@circumjovial.com | https://circumjovial.com
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The finite dual residual estimate in Section 6.4 of Yuanda Xu,
arXiv:2611.34546v1. The index set ranges over the ordered matrix entries.
The paper supplies the coefficient identity, nonnegative constraint pairing,
and the entrywise bound from the two positive semidefinite inequalities. -/

namespace XuOriginal

open scoped BigOperators

theorem dual_residual_lower {ι : Type*} (entries : Finset ι)
    (κ Y radius : ι → ℝ) (p c pairing : ℝ)
    (hid : p = c + pairing + ∑ i ∈ entries, κ i * Y i)
    (hpair : 0 ≤ pairing)
    (habs : ∀ i ∈ entries, |Y i| ≤ radius i) :
    c - (∑ i ∈ entries, |κ i| * radius i) ≤ p := by
  have hsum : (∑ i ∈ entries, -(|κ i| * radius i)) ≤
      ∑ i ∈ entries, κ i * Y i := by
    apply Finset.sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (habs i hi) (abs_nonneg (κ i))
    rw [← abs_mul] at h
    exact (neg_le_neg h).trans (neg_abs_le _)
  rw [Finset.sum_neg_distrib] at hsum
  linarith

/-- Rounding step in Section 6.6. The first rational truncates c down.
The second rounds the printed bound on the residual up.
The rational matrix certificate must establish both hypotheses. -/
theorem main_threshold_of_certificate {c residual : ℝ}
    (hc : (71274069505648300 : ℝ) / 10^17 ≤ c)
    (hr : residual ≤ (266376033908723 : ℝ) / 10^22) :
    (7127406684 : ℝ) / 10^10 ≤ c - residual := by
  have h : (7127406684 : ℝ) / 10^10 ≤
      71274069505648300 / 10^17 - 266376033908723 / 10^22 := by norm_num
  linarith

end XuOriginal
