/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Mathlib
namespace FortyBoxJointSpectral
open BigOperators Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nuclear charge for an arbitrary bounded Hermitian contraction, independent
of its commutation with the true core matrix. -/
theorem lower (a d : Matrix ι ι ℝ) (ha : a.IsHermitian)
    (hp : (1+d).PosSemidef) (hn : (1-d).PosSemidef) :
    -(∑ i, |ha.eigenvalues i|) ≤ (a*d).trace := by
  let u : Matrix ι ι ℝ := ha.eigenvectorUnitary
  let b : Matrix ι ι ℝ := star u*d*u
  have hu : star u*u=1 := Unitary.coe_star_mul_self _
  have sp := hp.conjTranspose_mul_mul_same u
  have sn := hn.conjTranspose_mul_mul_same u
  rw [←Matrix.star_eq_conjTranspose] at sp sn
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_one,hu] at sp sn
  have spec : a=u*diagonal ha.eigenvalues*star u := by
    simpa only [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp] using ha.spectral_theorem
  have tr : (a*d).trace=(diagonal ha.eigenvalues*b).trace := by
    conv_lhs => rw [spec]
    simp only [mul_assoc]
    rw [Matrix.trace_mul_comm u]
    simp only [b,mul_assoc]
  rw [tr,←Finset.sum_neg_distrib]
  unfold Matrix.trace
  apply Finset.sum_le_sum
  intro i _
  have h1 : (0:ℝ) ≤ 1+b i i := by
    simpa only [Matrix.add_apply,Matrix.one_apply_eq,b] using sp.diag_nonneg (i:=i)
  have h2 : (0:ℝ) ≤ 1-b i i := by
    simpa only [Matrix.sub_apply,Matrix.one_apply_eq,b] using sn.diag_nonneg (i:=i)
  change -|ha.eigenvalues i| ≤ (diagonal ha.eigenvalues*b) i i
  rw [Matrix.diagonal_mul]
  rcases le_total 0 (ha.eigenvalues i) with he|he
  · rw [abs_of_nonneg he]
    nlinarith [mul_nonneg he h1]
  · rw [abs_of_nonpos he]
    nlinarith [mul_nonneg (neg_nonneg.mpr he) h2]

end FortyBoxJointSpectral
