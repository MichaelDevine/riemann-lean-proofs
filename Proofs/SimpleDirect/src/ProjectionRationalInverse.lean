/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Finite variational value for the rational inverse detector coefficients. -/
import ProjectionMomentRows
noncomputable section
open scoped BigOperators Matrix
namespace FortyBoxProjection

theorem cast_form {I J : Type*} [Fintype I] [Fintype J]
    (a : I→ℚ) (G : Matrix I J ℚ) (b : J→ℚ) :
    form (fun i=>(a i:ℝ)) (fun i j=>(G i j:ℝ)) (fun j=>(b j:ℝ))=
      ((a ⬝ᵥ (G *ᵥ b) : ℚ):ℝ) := by
  simp only [form,dotProduct,Matrix.mulVec,Finset.mul_sum,Rat.cast_sum,Rat.cast_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

theorem transfer_dot {I J : Type*} [Fintype I] [Fintype J]
    (B : Matrix I J ℚ) (v : I→ℚ) (p : J→ℚ) :
    p ⬝ᵥ (B.transpose *ᵥ v)=v ⬝ᵥ (B *ᵥ p) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

theorem inverse_value {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (G : Matrix I I ℚ) (C : Matrix I J ℚ) (K : Matrix J J ℚ)
    (p : J→ℚ) (hg : IsUnit G.det) :
    let d := G⁻¹ *ᵥ (C *ᵥ p)
    2*(d ⬝ᵥ (C *ᵥ p)) - (d ⬝ᵥ (G *ᵥ d))+p ⬝ᵥ (K *ᵥ p) =
      p ⬝ᵥ ((C.transpose*G⁻¹*C+K) *ᵥ p) := by
  dsimp only
  have norm : G *ᵥ (G⁻¹ *ᵥ (C *ᵥ p))=C *ᵥ p := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv G hg,Matrix.one_mulVec]
  rw [norm,Matrix.add_mulVec,dotProduct_add,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,transfer_dot]
  ring

theorem total_inverse_value {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (G : Matrix I I ℚ) (C : Matrix I J ℚ) (K : Matrix J J ℚ) (p : J→ℚ) :
    let d := G⁻¹ *ᵥ (C *ᵥ p)
    2*(d ⬝ᵥ (C *ᵥ p)) - (d ⬝ᵥ (G *ᵥ d))+p ⬝ᵥ (K *ᵥ p) =
      p ⬝ᵥ ((C.transpose*G⁻¹*C+K) *ᵥ p) := by
  by_cases hg : IsUnit G.det
  · exact inverse_value G C K p hg
  · simp [Matrix.nonsing_inv_apply_not_isUnit G hg]

#print axioms total_inverse_value
end FortyBoxProjection
end
