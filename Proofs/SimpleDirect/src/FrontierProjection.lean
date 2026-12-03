/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Fixed real marked trials on the simple stratum give a lower matrix bound. -/
import FrontierClusters
import FrontierMixedAt
import JointStratumSandwich
noncomputable section
open Distinct67 Filter Topology FortyBoxProjection Matrix
open scoped BigOperators Matrix
namespace FrontierClusters
abbrev D := Fin 146
def ordinaryM : Matrix N N ℝ := fun i j => FrontierWords.ordinaryAt i j
def gramM : Matrix D D ℝ := fun i j => FrontierDetectors.gramAt i j
def physicalC : Matrix D N ℝ := FrontierCertifiedMixed.physicalAt
def H (C V : Matrix D N ℝ) : Matrix N N ℝ := C.transpose*V+V.transpose*C-V.transpose*gramM*V

theorem words_energy (rh : RiemannHypothesis) (w : TMA.HeightWeight) (x : N→ℝ) :
    MomentLimit w (energy (lin x W)) (form x ordinaryM x) := by
  rw [energy_eq]
  exact lin_moment w x x W W ordinaryM (FrontierWords.ordinary_RH rh w)

theorem detector_vanishes (v : D→ℝ) (T : ℝ) (z : Zero) (hz : Zeta23.zeroMult z ≠ 1) :
    lin v FrontierDetectors.detector T z=0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp [FrontierDetectors.detector,FortyBoxMarked.Mixed.physicalDetector,
    BHB.Red.deriv_zeta_eq_zero_of_mult_ne_one z hz]

theorem reward_limit (rh : RiemannHypothesis) (w : BHB.Weight) (x : N→ℝ) (v : D→ℝ) :
    MomentLimit w.toHeightWeight (reward (lin x W) (lin v FrontierDetectors.detector))
      (2*form v physicalC x - form v gramM v) := by
  have hc := lin_moment w.toHeightWeight v x FrontierDetectors.detector W physicalC
    (FrontierCertifiedMixed.actual_physicalAt rh w)
  have hg := lin_moment w.toHeightWeight v v FrontierDetectors.detector FrontierDetectors.detector gramM
    (FrontierDetectors.actual_gram rh w)
  have h := (hc.const_mul 2).add (hg.const_mul (-1))
  rw [show 2*form v physicalC x-form v gramM v =
      2*form v physicalC x + -1*form v gramM v by ring]
  apply h.congr
  intro T z
  simp only [reward,dot,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.star_def]
  ring

theorem projection_lower (rh : RiemannHypothesis) (w : BHB.Weight) {t:ℕ→ℝ} {s:NN}
    (ht : Tendsto t atTop atTop)
    (hs : ∀ i j, Tendsto (fun n => S w.toHeightWeight (t n) i j) atTop (𝓝 (s i j)))
    (x : N→ℝ) (v : D→ℝ) :
    2*form v physicalC x-form v gramM v ≤ form x s x := by
  have hr := reward_limit rh w x v
  have he := words_energy rh w.toHeightWeight x
  apply le_of_tendsto_of_tendsto ((ordinary_limit hr).comp ht) (form_converges rh w.toHeightWeight ht hs x)
  filter_upwards [ht.eventually (summable_eventually hr), ht.eventually (summable_eventually he),
    ht.eventually_gt_atTop 1] with n hR hE h1
  apply JointSmoothStrata.avg_mono _ h1 hR (simple_summable hE)
  intro z
  exact JointSmoothStrata.reward_le _ _ _ z (detector_vanishes v _ z)

theorem form_dot {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℝ) (m : Matrix I J ℝ) (b : J → ℝ) :
    form a m b = a ⬝ᵥ (m *ᵥ b) := by
  simp only [form,dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

theorem transpose_dot {I J : Type*} [Fintype I] [Fintype J]
    (b : Matrix I J ℝ) (v : I→ℝ) (x : J→ℝ) :
    x ⬝ᵥ (b.transpose *ᵥ v) = v ⬝ᵥ (b *ᵥ x) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

theorem fixed_form (x : N→ℝ) (c v : Matrix D N ℝ) :
    form x (H c v) x = 2*form (v *ᵥ x) c x - form (v *ᵥ x) gramM (v *ᵥ x) := by
  simp only [form_dot,H,Matrix.sub_mulVec,Matrix.add_mulVec,dotProduct_sub,dotProduct_add,
     ← Matrix.mulVec_mulVec,transpose_dot]
  rw [dotProduct_comm (c *ᵥ x) (v *ᵥ x), dotProduct_comm (gramM *ᵥ (v *ᵥ x)) (v *ᵥ x)]
  ring

#print axioms projection_lower
end FrontierClusters
end
