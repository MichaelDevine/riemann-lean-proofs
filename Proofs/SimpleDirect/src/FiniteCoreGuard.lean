/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Mathlib

namespace FortyBoxCoreGuard

open BigOperators
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def quad (a : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, a i j*x i*x j

def rowNorm (a : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, |a i j|

theorem pair_lower (a x y : ℝ) :
    0 ≤ |a| * x^2 + |a| * y^2 + 2*(a*x*y) := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg h (sq_nonneg (x+y))]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (x-y))]

/-- A signed rational residual of either sign is controlled on every real vector. -/
theorem row_guard (a : ι → ι → ℝ) (sym : ∀ i j, a i j = a j i)
    (g : ℝ) (bound : ∀ i, rowNorm a i ≤ g) (x : ι → ℝ) :
    0 ≤ quad a x + g * ∑ i, (x i)^2 := by
  have hswap : (∑ i, ∑ j, |a i j| * (x j)^2) = ∑ i, ∑ j, |a i j| * (x i)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [sym j i]
  have ht : (∑ i, ∑ j, 2*(a i j*x i*x j)) = 2*quad a x := by
    simp only [quad, Finset.mul_sum]
  have h : 0 ≤ ∑ i, ∑ j, (|a i j| * (x i)^2 + |a i j| * (x j)^2 + 2*(a i j*x i*x j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => pair_lower _ _ _
  simp only [Finset.sum_add_distrib] at h
  rw [hswap, ht] at h
  have hc : (∑ i, ∑ j, |a i j| * (x i)^2) ≤ g * ∑ i, (x i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (bound i) (sq_nonneg _)
  linarith

/-- If a trial Gram is an explicit sum of squares plus a small symmetric
residual, its one diagonal correction suffices for exact positivity. -/
theorem split_guard (a : ι → ι → ℝ) (sym : ∀ i j, a i j=a j i)
    (g : ℝ) (bound : ∀ i, rowNorm a i ≤ g) (x : ι → ℝ)
    (root : κ → ℝ) (target : ℝ)
    (h : target = (∑ k, (root k)^2) + quad a x + g*∑ i, (x i)^2) :
    0 ≤ target := by
  have h1 := row_guard a sym g bound x
  have h2 : 0 ≤ ∑ k, (root k)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Each projected test obeys the Gram deviation bound. No orthogonality is required. -/
theorem upper_guard (a : ι → ι → ℝ) (sym : ∀ i j, a i j=a j i)
    (g : ℝ) (bound : ∀ i, rowNorm a i ≤ g) (x : ι → ℝ) :
    quad a x ≤ g * ∑ i, (x i)^2 := by
  let b : ι → ι → ℝ := fun i j => -a i j
  have hs : ∀ i j, b i j=b j i := fun i j => congrArg Neg.neg (sym i j)
  have hb : ∀ i, rowNorm b i ≤ g := by
    intro i
    simpa only [rowNorm,b,abs_neg] using bound i
  have h := row_guard b hs g hb x
  have hneg : quad b x = -quad a x := by
    simp only [quad, b, neg_mul, Finset.sum_neg_distrib]
  rw [hneg] at h
  linarith

end FortyBoxCoreGuard
