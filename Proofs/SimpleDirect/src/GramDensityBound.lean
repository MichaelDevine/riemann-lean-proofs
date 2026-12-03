/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramContourDensity
open MeasureTheory Filter Topology Complex BHB BHB.MTP Distinct67
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

theorem density_bounded (rh : RiemannHypothesis) (i j : ℕ) (wt : Weight) {θ : ℝ}
    (hθ : 0 < θ) (ht : θ ≤ 1/2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ e α ν β w : ℂ, 4*radius ≤ ‖e‖ → ‖e‖ ≤ 6*radius →
      ‖α‖ ≤ radius → ‖ν‖ ≤ radius → ‖β‖ ≤ radius → ‖w‖ ≤ radius → ∀ l r : Label,
      ‖density l r i j wt θ T e α ν β w‖ ≤ K := by
  have hp : 0 < radius := by norm_num [radius]
  obtain ⟨A,hA,hss⟩ := scaled_cross_bounded rh i j hθ (by linarith) hp (by dsimp [radius]; linarith)
  obtain ⟨B,hB,hz⟩ := scaled_Z_uniform hp
  obtain ⟨D,hd⟩ := Ht_near wt
  let H := |wt.kap1|+|D|
  let Z := B+1/radius^2
  have hH : 0 ≤ H := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hZ : 0 ≤ Z := add_nonneg hB (by positivity)
  refine ⟨H*2*Z*A,by positivity,?_⟩
  filter_upwards [hss,hz,eventually_ge_atTop (7:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hs hZs hT hL
  intro e α ν β w h4 he ha hn hb hw l r
  let L := Real.log T
  have hl : 1 ≤ L := hL
  have hpL : 0 < L := zero_lt_one.trans_le hl
  have he0 : ‖e/(L:ℂ)‖ ≤ 6*rhoT T := by
    rw [norm_scaled _ hpL,←radius_at,←mul_div_assoc]
    exact div_le_div_of_nonneg_right he hpL.le
  have he1 : ‖e/(L:ℂ)‖ ≤ 1/2 := by
    rw [norm_scaled _ hpL]; exact (div_le_self (norm_nonneg _) hl).trans (he.trans (by norm_num [radius]))
  have hH1 : ‖Ht wt.h (1+e/(L:ℂ))‖ ≤ H := by
    have tri : ‖Ht wt.h (1+e/(L:ℂ))‖ ≤ ‖Ht wt.h (1+e/(L:ℂ))-(wt.kap1:ℂ)‖+‖(wt.kap1:ℂ)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (Ht wt.h (1+e/(L:ℂ))-(wt.kap1:ℂ)) (wt.kap1:ℂ)
    have hh := (hd _ he1).trans (mul_le_mul (le_abs_self D) (he1.trans (by norm_num : (1:ℝ)/2≤1)) (norm_nonneg _) (abs_nonneg _))
    rw [mul_one] at hh
    rw [Complex.norm_real,Real.norm_eq_abs] at tri
    dsimp [H]; linarith
  have hpow : ‖(((T/(2*π):ℝ):ℂ)^(e/(L:ℂ)))‖ ≤ 2 := by
    rw [cpow_eq_exp (by linarith)]; exact norm_exp_mul_L0_le hT he0
  have hzz : ‖scaledZ T e α ν β‖ ≤ Z := by
    have tr : ‖scaledZ T e α ν β‖ ≤ ‖scaledZ T e α ν β-Zl e α ν β‖+‖Zl e α ν β‖ := by
      simpa only [sub_add_cancel] using norm_add_le (scaledZ T e α ν β-Zl e α ν β) (Zl e α ν β)
    exact tr.trans (add_le_add ((hZs e α ν β h4 he ha hn hb).trans (div_le_self hB hl)) (norm_Zl_le hp h4 he ha hn hb))
  unfold density
  rw [norm_mul (_*_) (_*_),norm_mul (_*_) (scaledZ _ _ _ _ _),norm_mul (Ht _ _) _]
  exact mul_le_mul (mul_le_mul (mul_le_mul hH1 hpow (norm_nonneg _) hH) hzz (norm_nonneg _) (by positivity))
    (hs e α ν β w he ha hn hb hw l r) (norm_nonneg _) (by positivity)
end FortyBoxGram.Physical
end
