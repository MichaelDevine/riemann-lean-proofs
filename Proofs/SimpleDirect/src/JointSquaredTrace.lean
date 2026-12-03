/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import JointCharacteristicMass
namespace FortyBoxJointSpectral
open BigOperators Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_squared (a : Matrix ι ι ℝ) (ha : a.IsHermitian) :
    (a*a).trace = ∑ i,(ha.eigenvalues i)^2 := by
  let u : Matrix ι ι ℝ := ha.eigenvectorUnitary
  let d : Matrix ι ι ℝ := diagonal ha.eigenvalues
  have hu : star u*u=1 := Unitary.coe_star_mul_self _
  have spec : a=u*d*star u := by
    simpa only [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp] using ha.spectral_theorem
  have eq : a*a=u*(d*d)*star u := by
    calc
      _ = (u*d*star u)*(u*d*star u) := congrArg₂ (·*·) spec spec
      _ = u*d*(star u*u)*d*star u := by simp only [mul_assoc]
      _ = _ := by rw [hu,mul_one]; simp only [mul_assoc]
  rw [eq,Matrix.trace_mul_cycle,hu,one_mul]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  change (diagonal ha.eigenvalues*diagonal ha.eigenvalues) i i=_
  rw [Matrix.diagonal_mul,Matrix.diagonal_apply_eq,pow_two]

theorem symmetric_trace (a : Matrix ι ι ℝ) (ha : ∀ i j,a i j=a j i) :
    (a*a).trace = ∑ i,∑ j,(a i j)^2 := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  change ∑ j,a i j*a j i=_
  apply Finset.sum_congr rfl
  intro j _
  rw [←ha i j,pow_two]

end FortyBoxJointSpectral
