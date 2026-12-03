/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import JointHouseBudget
namespace FortyBoxJointSpectral
open BigOperators Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric E costs at most sqrt(dim times the sum of its squared entries)
in the contraction trace. The rational certificate uses its squared comparison. -/
theorem budget_frobenius (e : Matrix ι ι ℝ) (he : e.IsHermitian) (r : ℝ) (hr : 0≤r)
    (sq : (Fintype.card ι:ℝ)*(∑ i,∑ j,(e i j)^2)≤r^2) : Budget e r := by
  have sym (i j : ι) : e i j=e j i := by simpa using (he.apply j i)
  have mass := price_remaining he.eigenvalues (∅:Finset ι) 0 0 (e*e).trace r
    (by simp) (by simp) (trace_squared e he).symm hr
  have tail : ((Finset.univ \ (∅:Finset ι)).card:ℝ)*((e*e).trace-0)≤r^2 := by
    simpa [symmetric_trace e sym] using sq
  exact Budget.of_eigenvalues e he r (by simpa using mass tail)

/-- V is a free matrix of columns. The exact residual factorization price
requires no unitary, eigenvector, or independence assumption on those columns. -/
theorem free_factor (v : Matrix ι ι ℝ) (w : ι → ℝ) :
    Budget (v*diagonal w*star v) (∑ i,|w i| *(star v*v) i i) := by
  intro d hp hn
  let b := star v*d*v
  let g := star v*v
  have sp := hp.conjTranspose_mul_mul_same v
  have sn := hn.conjTranspose_mul_mul_same v
  rw [←Matrix.star_eq_conjTranspose] at sp sn
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_one] at sp sn
  have tr : ((v*diagonal w*star v)*d).trace=(diagonal w*b).trace := by
    simp only [mul_assoc]
    rw [Matrix.trace_mul_comm v]
    simp only [b,mul_assoc]
  rw [tr,←Finset.sum_neg_distrib]
  unfold Matrix.trace
  apply Finset.sum_le_sum
  intro i _
  have pl : 0≤ g i i+b i i := by simpa only [g,b,Matrix.add_apply] using sp.diag_nonneg (i:=i)
  have mi : 0≤ g i i-b i i := by simpa only [g,b,Matrix.sub_apply] using sn.diag_nonneg (i:=i)
  change -(|w i| *g i i) ≤ (diagonal w*b) i i
  rw [Matrix.diagonal_mul]
  rcases le_total 0 (w i) with hw|hw
  · rw [abs_of_nonneg hw]
    nlinarith only [mul_nonneg hw pl]
  · rw [abs_of_nonpos hw]
    nlinarith only [mul_nonneg (neg_nonneg.mpr hw) mi]

theorem free_approx (a v e : Matrix ι ι ℝ) (w : ι → ℝ) (rad : ℝ)
    (decomp : a=v*diagonal w*star v+e) (he : e.IsHermitian)
    (rpos : 0≤rad) (sq : (Fintype.card ι:ℝ)*(∑ i,∑ j,(e i j)^2)≤rad^2) :
    Budget a ((∑ i,|w i| *(star v*v) i i)+rad) := by
  intro d hp hn
  have h := free_factor v w d hp hn
  have g := budget_frobenius e he rad rpos sq d hp hn
  rw [decomp,add_mul,Matrix.trace_add]
  linarith
end FortyBoxJointSpectral
