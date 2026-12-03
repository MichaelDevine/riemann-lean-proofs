/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramSquareCauchy

open MeasureTheory Filter Topology Complex BHB.MTP
open scoped Real
noncomputable section
namespace FortyBoxGram.Native

theorem circle_dominated {r : ℝ} (hr : 0 < r) (n : ℕ) {F : ℝ → ℂ → ℂ} {G : ℂ → ℂ} {K : ℝ}
    (hcont : ∀ᶠ T in atTop, ContinuousOn (F T) (Metric.sphere 0 r))
    (hK : ∀ᶠ T in atTop, ∀ z : ℂ, ‖z‖ = r → ‖F T z‖ ≤ K)
    (hlim : ∀ z : ℂ, ‖z‖ = r → Tendsto (fun T => F T z) atTop (nhds (G z))) :
    Tendsto (fun T => cc r n (F T)) atTop (nhds (cc r n G)) := by
  let p := circleMap 0 r
  have pn (t : ℝ) : ‖p t‖=r := by simpa [p] using circleMap_mem_sphere (0:ℂ) hr.le t
  have pc : Continuous p := continuous_circleMap _ _
  have nz (t : ℝ) : p t ≠ 0 := circleMap_ne_center hr.ne'
  let k := fun t : ℝ => (p t*I)/(p t)^(n+1)
  have kc : Continuous k := (pc.mul continuous_const).div (pc.pow _) (fun t => pow_ne_zero _ (nz t))
  have kn (t : ℝ) : ‖k t‖=r/r^(n+1) := by
    simp only [k,norm_div,norm_pow,norm_mul,pn,norm_I,mul_one]
  have parameter (f : ℂ → ℂ) : cc r n f=(2*π*I)⁻¹*(∫ t in 0..(2*π),k t*f (p t)) := by
    unfold cc circleIntegral
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    simp only [deriv_circleMap,smul_eq_mul,p,k]; ring
  simp only [parameter,intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π)]
  apply Filter.Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => r/r^(n+1)*K)
  · filter_upwards [hcont] with T hc
    have H : Continuous fun t : ℝ => F T (p t) := hc.comp_continuous pc (circleMap_mem_sphere _ hr.le)
    exact (kc.mul H).aestronglyMeasurable
  · filter_upwards [hK] with T hb
    exact Eventually.of_forall fun t => by rw [norm_mul,kn]; exact mul_le_mul_of_nonneg_left (hb _ (pn t)) (by positivity)
  · exact integrable_const _
  · exact Eventually.of_forall fun t => (hlim _ (pn t)).const_mul (k t)

theorem cc_scaled (f : ℂ → ℂ) (n : ℕ) (r L : ℝ) (hL : L ≠ 0) :
    cc (r/L) n f = (L:ℂ)^n * cc r n (fun z => f (z/(L:ℂ))) := by
  have h : (L:ℂ) ≠ 0 := by exact_mod_cast hL
  have hm (t : ℝ) : circleMap 0 (r/L) t = circleMap 0 r t/(L:ℂ) := by
    simp only [circleMap,zero_add,ofReal_div]; ring
  unfold cc circleIntegral
  rw [mul_left_comm ((L:ℂ)^n) ((2*π*I:ℂ)⁻¹)]
  apply congrArg (fun z : ℂ => (2*π*I:ℂ)⁻¹*z)
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  simp only [deriv_circleMap,hm,smul_eq_mul,div_pow,pow_succ]
  field_simp [h] <;> ring
end FortyBoxGram.Native
end
