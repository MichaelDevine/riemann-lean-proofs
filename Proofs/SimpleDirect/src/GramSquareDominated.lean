/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramSquareCauchy

open MeasureTheory Filter Topology Complex BHB.MTP
open scoped Interval
noncomputable section
namespace FortyBoxGram.Native

theorem square_dominated {r : ℝ} (hr : 0 ≤ r) {F : ℝ → ℂ → ℂ} {G : ℂ → ℂ} {K : ℝ}
    (hcont : ∀ᶠ T in atTop, ContinuousOn (F T) (sqBdy r))
    (hK : ∀ᶠ T in atTop, ∀ z ∈ sqBdy r, ‖F T z‖ ≤ K)
    (hlim : ∀ z ∈ sqBdy r, Tendsto (fun T => F T z) atTop (nhds (G z))) :
    Tendsto (fun T => sqInt r (F T)) atTop (nhds (sqInt r G)) := by
  have hrr : -r ≤ r := by linarith
  have edge (p : ℝ → ℂ) (hp : Continuous p)
      (he : Set.MapsTo p (Set.Icc (-r) r) (sqBdy r)) :
      Tendsto (fun T => ∫ x in (-r)..r, F T (p x)) atTop (nhds (∫ x in (-r)..r, G (p x))) := by
    simp only [intervalIntegral.integral_of_le hrr]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => K)
    · filter_upwards [hcont] with T hT
      exact ((hT.comp hp.continuousOn he).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hK] with T ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact ht _ (he (Set.Ioc_subset_Icc_self hx))
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hlim _ (he (Set.Ioc_subset_Icc_self hx))
  have ab (x : ℝ) (h : x ∈ Set.Icc (-r) r) : |x| ≤ r := abs_le.mpr h
  have b := edge (fun x => (x:ℂ)+((-r:ℝ):ℂ)*I) (by fun_prop) (fun x hx => bottom_mem_sqBdy (ab x hx))
  have t := edge (fun x => (x:ℂ)+(r:ℂ)*I) (by fun_prop) (fun x hx => top_mem_sqBdy (ab x hx))
  have h := edge (fun x => (r:ℂ)+(x:ℂ)*I) (by fun_prop) (fun x hx => right_mem_sqBdy (ab x hx))
  have v := edge (fun x => ((-r:ℝ):ℂ)+(x:ℂ)*I) (by fun_prop) (fun x hx => left_mem_sqBdy (ab x hx))
  exact (((b.sub t).add (h.const_mul I)).sub (v.const_mul I))
end FortyBoxGram.Native
end
