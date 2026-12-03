/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import JointFrameCharge
import FiniteCoreGuard
namespace FortyBoxJointSpectral
open BigOperators Matrix FortyBoxCoreGuard
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem frame_guard (v : Matrix ι ι ℝ) (delta : ℝ)
    (rows : ∀ i,∑ j,|(v*star v-1) i j|≤delta) :
    (v*star v-(1-delta) • (1:Matrix ι ι ℝ)).PosSemidef := by
  let e := v*star v-1
  have he : e.IsHermitian := by
    unfold e Matrix.IsHermitian
    simp [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.star_eq_conjTranspose]
  have hs (i j : ι) : e i j=e j i := by simpa using he.apply j i
  have eq : v*star v-(1-delta) • (1:Matrix ι ι ℝ)=e+delta • 1 := by
    simp [e,sub_smul]
    abel
  rw [eq]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact he.add (by simp [Matrix.IsHermitian,Matrix.conjTranspose_smul])
  · intro x
    have h := row_guard e hs delta rows x
    have eqx : star x ⬝ᵥ (e+delta • 1).mulVec x =
        quad e x+delta*(∑ i,(x i)^2) := by
      rw [Matrix.add_mulVec,dotProduct_add,Matrix.smul_mulVec,Matrix.one_mulVec]
      simp [quad,dotProduct,mulVec,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
        mul_assoc,mul_left_comm,mul_comm,pow_two]
    rwa [eqx]
end FortyBoxJointSpectral
