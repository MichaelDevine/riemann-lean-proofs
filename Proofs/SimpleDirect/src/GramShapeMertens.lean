/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramShapeLimit

open MeasureTheory Filter Topology Distinct67
open scoped BigOperators
noncomputable section
namespace FortyBoxGram.Physical

def residualAmplitude {d : ℕ} (θ : ℝ) (s t : Finset (Fin d)) (A Q : ℝ → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ v in (0:ℝ)..max 0 (min (remLog θ s x) (remLog θ t x)),
    A (remLog θ s x-v)*Q (remLog θ t x-v)

theorem residualAmplitude_cont {d : ℕ} (θ : ℝ) (s t : Finset (Fin d)) {A Q : ℝ → ℂ}
    (hA : Continuous A) (hQ : Continuous Q) : Continuous (residualAmplitude θ s t A Q) := by
  have hr (V : Finset (Fin d)) : Continuous (remLog θ V) := by unfold remLog; fun_prop
  unfold residualAmplitude
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (x : Fin d → ℝ) v => A (remLog θ s x-v)*Q (remLog θ t x-v)) ?_
      (continuous_const.max ((hr s).min (hr t)))
  change Continuous (fun z : (Fin d → ℝ) × ℝ =>
    A (remLog θ s z.1-z.2)*Q (remLog θ t z.1-z.2))
  exact (hA.comp (((hr s).comp continuous_fst).sub continuous_snd)).mul
    (hQ.comp (((hr t).comp continuous_fst).sub continuous_snd))

/-- Every fixed matching and mask with its *actual* arithmetic phases,
at fixed scaled contour arguments, converges to the physical multiple
integral. Either real or imaginary projection is allowed, including the
dimension-zero term and cases where the limiting phase vanishes. -/
theorem truePrimeSum_mertens {d : ℕ} {θ ρ : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) (hρ : 0 < ρ)
    (hρl : ρ*θ ≤ 1/100) (r : Fin d → ℕ) (e α ν β w : ℂ) (k : Fin d → PrimeRole)
    (he : ‖e‖ ≤ 6*ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ)
    (s t : Finset (Fin d)) (hc : ∀ i, i ∈ s ∨ i ∈ t) {A Q : ℝ → ℂ} (hA : Continuous A) (hQ : Continuous Q)
    (proj : ℂ →L[ℝ] ℝ) :
    Tendsto (fun T : ℝ => proj (truePrimeSum θ T r e α ν β w k (residualAmplitude θ s t A Q))) atTop
      (nhds (∫ x in Set.Ici (0:Fin d → ℝ), proj (primeIntegrand θ s t r A Q (roleProduct e α ν β w k) x))) := by
  let H := residualAmplitude θ s t A Q
  let F := fun T => truePrimeSum θ T r e α ν β w k H
  let G := fun T => pulsePrimeSum θ T r e α ν β w k H
  obtain ⟨C,hC,h⟩ := truePrimeSum_error hθ ht hρ hρl r e α ν β w k he hα hν hβ hw H
    (residualAmplitude_cont θ s t hA hQ)
  have hd : Tendsto (fun T => F T-G T) atTop (nhds 0) := by
    have hinn : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (nhds 0) :=
      Real.tendsto_log_atTop.inv_tendsto_atTop
    have hr : Tendsto (fun T : ℝ => C/(Real.log T)^2) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using ((hinn.pow 2).const_mul C)
    refine squeeze_zero_norm' ?_ hr
    filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT hl
    exact h T hT hl
  have hc' := physical_prime_sum_tendsto θ s t r hc hA hQ (roleProduct_cont e α ν β w k) proj
  have eg (T : ℝ) : proj (G T) = ∑ p ∈ distinctPrimeTuples d (T^θ), (∏ i, (un T (p i))^(r i+2)/(p i:ℝ))*
      proj (pulseAmplitude θ s t A Q (roleProduct e α ν β w k) (fun i => un T (p i))) := by
    dsimp only [G,pulsePrimeSum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [←Complex.real_smul,map_smul,smul_eq_mul]
    rfl
  have gg := hc'.congr' (Eventually.of_forall (fun T => (eg T).symm))
  have tt : Tendsto (fun T => proj (F T-G T)) atTop (nhds 0) := by
    simpa only [Function.comp_def,map_zero] using (proj.continuous.tendsto 0).comp hd
  simpa only [map_sub,sub_add_cancel,zero_add] using tt.add gg

end FortyBoxGram.Physical
end
