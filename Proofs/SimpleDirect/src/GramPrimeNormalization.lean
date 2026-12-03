/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramMidpointContour
import GramCubicContour

open MeasureTheory Filter Topology Complex BHB BHB.MTP Distinct67
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

theorem normMain_poly (g : FortyBoxMellin.Family) (wt : Weight) (θ : ℝ) :
    ∀ᶠ T : ℝ in atTop, PolyCont radius (normMain g wt θ T) := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht
  have hT : 0 < T := zero_lt_one.trans ht
  let L := Real.log T
  have hp : 0<L := Real.log_pos ht
  have hn (z : ℂ) (hz : ‖z‖≤radius) : ‖z/(L:ℂ)‖ ≤ rhoT T := by
    rw [norm_scaled _ hp,←radius_at]; exact div_le_div_of_nonneg_right hz hp.le
  have hc := FortyBoxMellin.BHB.MTP.polyCont_MainPsh g wt θ hT (rhoT T)
  apply PolyCont.const_mul
  apply CA.PolyCont.comp₄ hc (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  intro x hx
  exact ⟨hn _ hx.1,hn _ hx.2.1,hn _ hx.2.2.1,hn _ hx.2.2.2⟩

theorem normMain_cubic (g : FortyBoxMellin.Family) (wt : Weight) {θ T : ℝ} (ht : 1<T) :
    DDc radius (normMain g wt θ T) =
      (-(π:ℂ)/(T:ℂ))*((Real.log T:ℂ)^3)⁻¹*FortyBoxMellin.BHB.MainP g wt.h θ T := by
  let F := FortyBoxMellin.BHB.MTP.MainPsh g wt.h θ T
  have hr := rhoT_pos ht
  have hm := FortyBoxMellin.BHB.MTP.MainP_eq_DDc g wt θ (zero_lt_one.trans ht) hr
  have hL := (Real.log_pos ht).ne'
  have hcL : (Real.log T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL
  rw [hm,←radius_at,ddc_scaled radius (Real.log T) hL]
  unfold normMain
  rw [DDc_const_mul]
  field_simp [hcL] <;> ring

theorem crossJJ_bounded (rh : RiemannHypothesis) (i j : ℕ) (wt : Weight) {θ:ℝ} (hθ : 0<θ) (ht : θ≤1/2) :
    ∃ B : ℝ, ∀ᶠ T : ℝ in atTop, ∀ a b c d : ℂ, ‖a‖≤radius → ‖b‖≤radius → ‖c‖≤radius → ‖d‖≤radius →
    ∀ l r : Label, let L := Real.log T
    ‖crossJJ l r i j wt θ T (a/L) (b/L) (c/L) (d/L)‖ ≤ B := by
  obtain ⟨K,_,hk⟩ := density_bounded rh i j wt hθ ht
  refine ⟨‖(2*π*I:ℂ)⁻¹‖*(8*(4*radius)*K),?_⟩
  filter_upwards [hk,eventually_gt_atTop (1:ℝ)] with T h ht
  intro a b c d ha hb hc hd l r
  dsimp only
  rw [scaled_crossJJ l r i j wt ht,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_sqInt_le (by norm_num [radius])
  intro z hz
  exact h z a b c d (norm_ge_of_mem_sqBdy hz) ((norm_le_of_mem_sqBdy hz).trans_eq (by ring)) ha hb hc hd l r
end FortyBoxGram.Physical
end
