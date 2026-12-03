/-
Author and submission contact: Michael Devine
mike@circumjovial.com
https://circumjovial.com
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace FortyBoxMarked

/-- Physical normalized logarithm of a prime in the mollifier. -/
noncomputable def xp (L : ℝ) (p : ℕ) : ℝ := Real.log p / L

theorem sum_xp_le {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, xp L p ≤ Real.log n / L := by
  have hp : ∀ p ∈ n.primeFactors, p ≠ 0 := fun p h =>
    (Nat.prime_of_mem_primeFactors h).ne_zero
  have hd := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hnprod : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos (fun p h => Nat.pos_of_ne_zero (hp p h))
  have hl : Real.log ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast hnprod) (by exact_mod_cast hd)
  have hx : ∀ p ∈ n.primeFactors, (p : ℝ) ≠ 0 := by exact_mod_cast hp
  simpa [xp, ← Finset.sum_div, Nat.cast_prod, Real.log_prod hx] using
    (div_le_div_of_nonneg_right hl hL.le)

theorem xp_nonneg {L : ℝ} (hL : 0 < L) {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 ≤ xp L p := by
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast
    (Nat.prime_of_mem_primeFactors hp).one_le)) hL.le

theorem oneMark_le {L θ : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (hc : Real.log n / L ≤ θ) (ht : θ ≤ 1) (r : ℕ) :
    ∑ p ∈ n.primeFactors, (xp L p)^(r+1) ≤ θ := by
  have ha := (sum_xp_le hL hn).trans hc
  refine le_trans (Finset.sum_le_sum fun p hp => ?_) ha
  have h0 := xp_nonneg hL hp
  have h1 : xp L p ≤ 1 := ((Finset.single_le_sum
    (f := xp L) (fun q hq => xp_nonneg hL hq) hp).trans ha).trans ht
  rw [pow_succ]
  exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)

/-- Labels are ordered; deleting the first prime enforces distinctness. -/
noncomputable def twoMark (L : ℝ) (n r s : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (xp L p)^(r+1) *
    ∑ q ∈ n.primeFactors.erase p, (xp L q)^(s+1)

theorem twoMark_le {L θ : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (hc : Real.log n / L ≤ θ) (ht : θ ≤ 1) (r s : ℕ) :
    twoMark L n r s ≤ θ^2 := by
  have hθ : 0 ≤ θ := by
    exact (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hL.le).trans hc
  have hinner (p : ℕ) : ∑ q ∈ n.primeFactors.erase p, (xp L q)^(s+1) ≤ θ := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p n.primeFactors)
      (fun q hq _ => pow_nonneg (xp_nonneg hL hq) _)).trans (oneMark_le hL hn hc ht s)
  unfold twoMark
  calc
    _ ≤ ∑ p ∈ n.primeFactors, (xp L p)^(r+1) * θ := by
      exact Finset.sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_left (hinner p) (pow_nonneg (xp_nonneg hL hp) _)
    _ = (∑ p ∈ n.primeFactors, (xp L p)^(r+1)) * θ := by rw [Finset.sum_mul]
    _ ≤ θ^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (oneMark_le hL hn hc ht r) hθ

/-- A bounded complex coefficient may vanish at one. Add a large constant
inside the same cutoff before invoking a submultiplicative-coefficient theorem. -/
noncomputable def lifted (Y : ℕ) (B : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ≤ Y then (3 * (B + 1) : ℝ) + a n else 0

theorem lifted_submultiplicative {B : ℝ} (hB : 0 ≤ B) {a : ℕ → ℂ}
    (ha : ∀ n, ‖a n‖ ≤ B) (Y : ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ‖lifted Y B a (m*n)‖ ≤ ‖lifted Y B a m‖ * ‖lifted Y B a n‖ := by
  have hc : 0 ≤ 3*(B+1) := by positivity
  have normC : ‖((3*(B+1) : ℝ) : ℂ)‖ = 3*(B+1) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  by_cases h : m*n ≤ Y
  · have h1 : m ≤ Y := (Nat.le_mul_of_pos_right m hn).trans h
    have h2 : n ≤ Y := (Nat.le_mul_of_pos_left n hm).trans h
    simp only [lifted, if_pos h, if_pos h1, if_pos h2]
    have low (k : ℕ) : 2*B+3 ≤ ‖((3*(B+1) : ℝ) : ℂ) + a k‖ := by
      have v := norm_sub_norm_le (((3*(B+1) : ℝ) : ℂ)) (-a k)
      simp only [sub_neg_eq_add, norm_neg, normC] at v
      linarith [ha k]
    have hi := norm_add_le (((3*(B+1) : ℝ) : ℂ)) (a (m*n))
    rw [normC] at hi
    have hp := mul_le_mul (low m) (low n) (by positivity : 0 ≤ 2*B+3) (norm_nonneg _)
    nlinarith [ha (m*n), sq_nonneg B]
  · simp only [lifted, if_neg h, norm_zero]
    positivity

end FortyBoxMarked
