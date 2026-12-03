-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

noncomputable section

namespace ZeroMultiplicity.Reflected

open MeasureTheory Metric Set Filter
open scoped Topology

/-- Differentiation under a fixed integrable weight, using local compactness to
supply a common dominating function for the next jet. -/
theorem integral_compact_hasDerivAt {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {g : X → ℂ}
    (hg : Integrable g μ) (F : ℕ → ℂ → X → ℂ)
    (hc : ∀ i, Continuous (Function.uncurry (F i)))
    (hd : ∀ i z t, HasDerivAt (fun v => F i v t) (F (i + 1) z t) z)
    (i : ℕ) (v : ℂ) :
    HasDerivAt (fun w => ∫ t, g t * F i w t ∂μ) (∫ t, g t * F (i+1) v t ∂μ) v := by
  have hc' (i : ℕ) (v : ℂ) : Continuous (F i v) :=
    (hc i).comp (continuous_const.prodMk continuous_id)
  have hi (i : ℕ) (v : ℂ) : Integrable (fun t => g t * F i v t) μ := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hc' i v).continuousOn
    exact hg.mul_bdd (hc' i v).aestronglyMeasurable (ae_of_all _ (fun t => hB t trivial))
  have compact := (isCompact_closedBall v 1).prod (isCompact_univ : IsCompact (univ : Set X))
  obtain ⟨B, hB⟩ := compact.exists_bound_of_continuousOn (hc (i+1)).continuousOn
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w t => g t * F i w t) (F' := fun w t => g t * F (i+1) w t)
    (bound := fun t => ‖g t‖ * B) (s := ball v 1)
    (ball_mem_nhds v (by norm_num)) (Eventually.of_forall fun w => (hi i w).aestronglyMeasurable)
    (hi i v) (hi (i+1) v).aestronglyMeasurable ?_ (hg.norm.mul_const B) ?_).2
  · apply ae_of_all
    intro t w hw
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left
      (hB (w,t) ⟨ball_subset_closedBall hw, trivial⟩) (norm_nonneg _))
  · exact ae_of_all _ (fun t w _ => (hd i w t).const_mul (g t))

/-- All parameter derivatives commute with integration on a compact parameter space.
The fixed integrable weight may have jumps; in particular bin truncations do not need
to be smoothed. Only the kernel and its jets need joint continuity. -/
theorem jet_integral_compact {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {g : X → ℂ}
    (hg : Integrable g μ) (F : ℕ → ℂ → X → ℂ)
    (hc : ∀ i, Continuous (Function.uncurry (F i)))
    (hd : ∀ i z t, HasDerivAt (fun v => F i v t) (F (i + 1) z t) z)
    (j : ℕ) (a : ℂ) :
    iteratedDeriv j (fun v => ∫ t, g t * F 0 v t ∂μ) a = ∫ t, g t * F j a t ∂μ := by
  have heq (n : ℕ) : iteratedDeriv n (fun w => ∫ t, g t * F 0 w t ∂μ) =
      (fun w => ∫ t, g t * F n w t ∂μ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      exact funext (fun w => (integral_compact_hasDerivAt hg F hc hd n w).deriv)
  exact congrFun (heq j) a

end ZeroMultiplicity.Reflected
