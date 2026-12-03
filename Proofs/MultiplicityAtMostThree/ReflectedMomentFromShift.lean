-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import ReflectedShiftTransfer
import ReflectedFiniteMoment
import ReflectedIntegratedKernel

noncomputable section

namespace ZeroMultiplicity.Reflected

open Metric MeasureTheory Set
open scoped Topology

/-- The coefficient j! [a^j] G_a, for j > 0. -/
def momentCoeff (n : ℕ) (P I p J x : ℂ) : ℂ :=
  (P+I)*(-x)^n + (J-I)*(-1)^n +
  (-P)*((-x)^(n+1)/(n+1 : ℕ)) + (P-p)*((-1)^(n+1)/(n+1 : ℕ))

/-- Endpoint form of the derivative consequence of the shifted contour estimate.
Use the multiset of zero indices as S, z_i = 1 - rho_i,
w_i = B(1-rho_i) D(rho_i), A = (U/(2 pi)) L, and C = O(T).
The only analytic-number-theory estimate supplied as an argument is hbound. -/
theorem reflected_moment_from_shift {ι X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {g : X → ℂ}
    (hg : Integrable g μ) (P I : ℂ) {p J x : X → ℂ}
    (hp : Continuous p) (hJ : Continuous J) (hx : Continuous x)
    (S : Finset ι) (w z : ι → ℂ) {L C : ℝ} (hL : 0 < L) (A : ℂ)
    (hnopole : ∀ i ∈ S, ∀ a ∈ closedBall (0 : ℂ) (1/(16*L)), z i + a ≠ 1)
    (hbound : ∀ a ∈ sphere (0 : ℂ) (1/(16*L)),
       ‖shiftedFinite S w z a - A * ∫ t, g t * kernel P I (p t) (J t) (x t) ((L:ℂ)*a) ∂μ‖ ≤ C)
    (j : ℕ) (hj : 0 < j) :
    ‖(∑ i ∈ S, w i * iteratedDeriv j riemannZeta (z i)) -
      A * (L : ℂ)^j * ∫ t, g t * momentCoeff j P I (p t) (J t) (x t) ∂μ‖ ≤
      (j.factorial : ℝ) * C * (16*L)^j := by
  let K := fun a => ∫ t, g t * kernel P I (p t) (J t) (x t) a ∂μ
  let G := fun a : ℂ => A * K ((L : ℂ)*a)
  have hK : Differentiable ℂ K := integrated_kernel_differentiable hg P I hp hJ hx
  have hG : Differentiable ℂ G :=
    (differentiable_const A).mul (hK.comp ((differentiable_const (L : ℂ)).mul differentiable_id))
  have hr : 0 < 1 / (16*L) := by positivity
  have hF : DifferentiableOn ℂ (shiftedFinite S w z) (closedBall (0 : ℂ) (1/(16*L))) := by
    intro a ha
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.fun_sum
    intro i hi
    have houter := differentiableAt_riemannZeta (hnopole i hi a ha)
    exact (differentiableAt_const (w i)).mul (houter.comp a ((differentiableAt_const (z i)).add differentiableAt_id))
  have hs : ∀ i ∈ S, z i ≠ 1 := fun i hi => by
    simpa only [add_zero] using hnopole i hi 0 (mem_closedBall_self hr.le)
  have ht := cauchy_shift_difference (F := shiftedFinite S w z) (G := G) hL j
    (hF.analyticAt (closedBall_mem_nhds _ hr)).contDiffAt hG.contDiff.contDiffAt
    ((hF.diffContOnCl_ball (Subset.rfl)).sub hG.diffContOnCl) hbound
  have hjet : iteratedDeriv j G 0 = A * (L : ℂ)^j *
      ∫ t, g t * momentCoeff j P I (p t) (J t) (x t) ∂μ := by
    change iteratedDeriv j (fun a : ℂ => A * K ((L : ℂ)*a)) 0 = _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hK.contDiff]
    simp only [mul_zero, K, integrated_kernel_jet hg P I hp hJ hx j hj, momentCoeff, mul_assoc]
  rwa [shiftedFinite_jet S w z hs, hjet] at ht

end ZeroMultiplicity.Reflected
