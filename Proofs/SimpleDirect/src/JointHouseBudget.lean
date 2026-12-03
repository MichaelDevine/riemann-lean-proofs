/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import JointTracePerturb
namespace FortyBoxJointSpectral
open BigOperators Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Budget (a : Matrix ι ι ℝ) (cost : ℝ) : Prop :=
  ∀ d : Matrix ι ι ℝ,(1+d).PosSemidef → (1-d).PosSemidef → -cost ≤ (a*d).trace

theorem Budget.add_error (a e : Matrix ι ι ℝ) (cost extra : ℝ)
    (ha : Budget a cost) (he : (∑ i,∑ j,|e i j|) ≤ extra) : Budget (a+e) (cost+extra) := by
  intro d hp hn
  have h := ha d hp hn
  have r := error_lower e d hp hn
  rw [add_mul,Matrix.trace_add]
  linarith

theorem Budget.orthogonal (a u : Matrix ι ι ℝ) (cost : ℝ) (hu : star u*u=1)
    (ha : Budget a cost) : Budget (u*a*star u) cost := by
  intro d hp hn
  let b := star u*d*u
  have sp := hp.conjTranspose_mul_mul_same u
  have sn := hn.conjTranspose_mul_mul_same u
  rw [←Matrix.star_eq_conjTranspose] at sp sn
  simp only [mul_add,add_mul,mul_sub,sub_mul,mul_one,hu] at sp sn
  have hh := ha b sp sn
  have tr : ((u*a*star u)*d).trace=(a*b).trace := by
    simp only [mul_assoc]
    rw [Matrix.trace_mul_comm u]
    simp only [b,mul_assoc]
  rw [tr]
  exact hh

theorem Budget.of_eigenvalues (a : Matrix ι ι ℝ) (ha : a.IsHermitian) (c : ℝ)
    (bound : (∑ i,|ha.eigenvalues i|) ≤ c) : Budget a c := by
  intro d hp hn
  have h := lower a d ha hp hn
  linarith

end FortyBoxJointSpectral
