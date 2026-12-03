/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import JointIntervalPrice
namespace FortyBoxJointSpectral
open BigOperators Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem pair_quadratic (a : Matrix ι ι ℝ) (ha : a.PosSemidef) (i j : ι) (t : ℝ) :
    0 ≤ a i i+t*a i j + t*a j i + t^2*a j j := by
  have v := ha.dotProduct_mulVec_nonneg (Pi.single i (1:ℝ)+Pi.single j t)
  simpa [Matrix.mulVec_add,add_dotProduct,dotProduct_add,Matrix.mulVec_single,
    single_dotProduct,star_add,Pi.star_def,Pi.single_apply,Matrix.col,smul_eq_mul,pow_two,
    mul_add,add_mul,add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm] using v

theorem abs_entry (d : Matrix ι ι ℝ) (hp : (1+d).PosSemidef) (hn : (1-d).PosSemidef)
    (i j : ι) : |d i j| ≤ 1 := by
  by_cases h : i=j
  · subst j
    have a := hp.diag_nonneg (i:=i)
    have b := hn.diag_nonneg (i:=i)
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply_eq] at a b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have symm := hp.isHermitian.apply i j
    simp [Matrix.one_apply,h,Ne.symm h] at symm
    have pp := pair_quadratic _ hp i j 1
    have pn := pair_quadratic _ hp i j (-1)
    have np := pair_quadratic _ hn i j 1
    have nn := pair_quadratic _ hn i j (-1)
    simp [Matrix.one_apply,h,Ne.symm h] at pp pn np nn
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A rounded symmetric update changes a contraction trace by at most the
sum of its absolute entrywise rounding errors. -/
theorem error_lower (e d : Matrix ι ι ℝ) (hp : (1+d).PosSemidef) (hn : (1-d).PosSemidef) :
    -(∑ i,∑ j,|e i j|) ≤ (e*d).trace := by
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hab := abs_entry d hp hn j i
  have hupper := mul_le_mul_of_nonneg_left hab (abs_nonneg (e i j))
  rw [←abs_mul,mul_one] at hupper
  exact (abs_le.mp hupper).1
end FortyBoxJointSpectral
