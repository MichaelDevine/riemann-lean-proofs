/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramContourFactors

open MeasureTheory Filter Topology Complex BHB BHB.MT BHB.MTP Distinct67
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

abbrev radius : ℝ := 1/50

theorem radius_at (T : ℝ) : radius/Real.log T=rhoT T := by unfold rhoT; dsimp [radius]; ring

theorem scaled_phases (weight : Weight) (e : ℂ) :
    Tendsto (fun T : ℝ => Ht weight.h (1+e/(Real.log T:ℂ)) *
      (((T/(2*π):ℝ):ℂ)^(e/(Real.log T:ℂ)))) atTop (nhds ((weight.kap1:ℂ)*exp e)) := by
  have hin : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (nhds 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have hc := (Complex.continuous_ofReal.tendsto _).comp hin
  have he : Tendsto (fun T : ℝ => e/(Real.log T:ℂ)) atTop (nhds 0) := by
    simpa only [Function.comp_def,ofReal_zero,ofReal_inv,div_eq_mul_inv,mul_zero] using hc.const_mul e
  have H1 := (Ht_differentiableAt weight (s:=1) (by norm_num)).continuousAt.tendsto.comp
    (show Tendsto (fun T : ℝ => 1+e/(Real.log T:ℂ)) atTop (nhds 1) from by simpa only [add_zero] using he.const_add 1)
  have H2 : Tendsto (fun T : ℝ => L0 T / Real.log T) atTop (nhds 1) := by
    have := (hin.const_mul (Real.log (2*π))).const_sub 1
    have hc0 : Tendsto (fun T : ℝ => 1-Real.log (2*π)*(Real.log T)⁻¹) atTop (nhds 1) := by simpa only [mul_zero,sub_zero] using this
    apply hc0.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    rw [L0,Real.log_div (by linarith) (by positivity)]
    field_simp [(Real.log_pos hT).ne']
  have H3 := (Complex.continuous_ofReal.tendsto _).comp H2
  have H4 : Tendsto (fun T : ℝ => (((T/(2*π):ℝ):ℂ)^(e/(Real.log T:ℂ)))) atTop (nhds (exp e)) := by
    have H3a : Tendsto (fun T : ℝ => e*((L0 T / Real.log T:ℝ):ℂ)) atTop (nhds e) := by
      simpa only [ofReal_one,mul_one,Function.comp_apply] using H3.const_mul e
    apply (Complex.continuous_exp.continuousAt.tendsto.comp H3a).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [cpow_eq_exp hT]
    apply congrArg Complex.exp
    change e*((L0 T / Real.log T : ℝ):ℂ) = e/(Real.log T:ℂ)*(L0 T:ℂ)
    rw [ofReal_div]; ring
  simpa only [add_zero,Ht_one,Function.comp_def] using H1.mul H4

theorem scaled_z_tendsto {ρ : ℝ} (hρ : 0 < ρ) (e α ν β : ℂ)
    (h4 : 4*ρ ≤ ‖e‖) (he : ‖e‖ ≤ 6*ρ) (ha : ‖α‖ ≤ ρ) (hn : ‖ν‖ ≤ ρ) (hb : ‖β‖ ≤ ρ) :
    Tendsto (fun T : ℝ => scaledZ T e α ν β) atTop (nhds (Zl e α ν β)) := by
  obtain ⟨C,_,h⟩ := scaled_Z_uniform hρ
  have hi := (show Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (nhds 0) from Real.tendsto_log_atTop.inv_tendsto_atTop).const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (show Tendsto (fun T : ℝ => C/Real.log T) _ (nhds 0) from by simpa only [div_eq_mul_inv,mul_zero] using hi)
  filter_upwards [h] with T ht
  exact ht e α ν β h4 he ha hn hb

def density (l r : Label) (i j : ℕ) (wt : Weight) (θ T : ℝ) (e α ν β w : ℂ) : ℂ :=
  (Ht wt.h (1+e/(Real.log T:ℂ))*(((T/(2*π):ℝ):ℂ)^(e/(Real.log T:ℂ)))) *
  scaledZ T e α ν β * ((Real.log T:ℂ)*scaledCross l r i j θ T e α ν β w)

theorem density_limit (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) (wt : Weight) {θ : ℝ} (hθ : 0<θ) (ht : θ ≤ 1/2)
    (e α ν β w : ℂ) (h4 : 4*radius ≤ ‖e‖) (he : ‖e‖ ≤ 6*radius) (ha : ‖α‖ ≤ radius)
    (hn : ‖ν‖ ≤ radius) (hb : ‖β‖ ≤ radius) (hw : ‖w‖ ≤ radius) :
    Tendsto (fun T : ℝ => density l r i j wt θ T e α ν β w) atTop
      (nhds (((wt.kap1:ℂ)*exp e)*Zl e α ν β * crossLimitC l r i j θ e α ν β w)) :=
  ((scaled_phases wt e).mul (scaled_z_tendsto (by norm_num [radius]) e α ν β h4 he ha hn hb)).mul
    (marked_crossSS_complex rh l r hl hr i j hθ (by linarith) (by norm_num [radius])
      (by dsimp [radius]; linarith) e α ν β w he ha hn hb hw)
end FortyBoxGram.Physical
end
