/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Diagonal domination of an explicitly checked integer residual. -/
import JointGuardInput
noncomputable section
open Matrix FortyBoxCoreGuard
open scoped BigOperators
namespace FortyBoxSimpleRelease

theorem diag_dominant {I : Type*} [Fintype I] [DecidableEq I] (m : Matrix I I ℝ)
    (h : m.IsHermitian) (rows : ∀ i,∑ j,(if i=j then 0 else |m i j|) ≤ m i i) : m.PosSemidef := by
  let a := fun i j=>if i=j then 0 else m i j
  have ha (i j : I) : a i j=a j i := by
    have he : m i j=m j i := by simpa using h.apply j i
    by_cases e:i=j <;> simp [a,e,Ne.symm,he]
  have row (i : I) : ∑ j,|a i j| ≤ m i i := by
    simpa only [a,apply_ite abs,abs_zero] using rows i
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h
  intro x
  have non : 0 ≤ ∑ i,∑ j,(|a i j| *(x i)^2+|a i j| *(x j)^2+2*(a i j*x i*x j)) :=
    Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>pair_lower _ _ _
  have rev : (∑ i,∑ j,|a i j| *(x j)^2)=∑ i,∑ j,|a i j| *(x i)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; rw [ha i j]
  have bound : (∑ i,∑ j,|a i j| *(x i)^2) ≤ ∑ i,m i i*(x i)^2 := by
    apply Finset.sum_le_sum; intro i _
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (row i) (sq_nonneg _)
  simp only [Finset.sum_add_distrib,rev,←Finset.mul_sum] at non
  have diag (i : I) : (∑ j,m i j*x i*x j)=(∑ j,a i j*x i*x j)+m i i*(x i)^2 := by
    have cell (j : I) : m i j*x i*x j=a i j*x i*x j+(if j=i then m i i*(x i)^2 else 0) := by
      by_cases eq:i=j <;> simp [a,eq,Ne.symm,pow_two,mul_assoc]
    simp only [cell,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have align : star x ⬝ᵥ m.mulVec x=(∑ i,∑ j,a i j*x i*x j)+∑ i,m i i*(x i)^2 := by
    simp only [dotProduct,mulVec,Pi.star_apply,star_trivial,Finset.mul_sum]
    have cell (i j : I) : x i*(m i j*x j)=m i j*x i*x j := by ring
    simp only [cell,diag,Finset.sum_add_distrib]
  rw [align]; linarith only [non,bound]

end FortyBoxSimpleRelease
end
