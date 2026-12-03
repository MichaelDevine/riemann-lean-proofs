/- Michael Devine <mike@circumjovial.com> · https://circumjovial.com
   Complementing the smoothed simple count to obtain the sharp-window input. -/
import SharedSimpleWindows

noncomputable section
open Filter MeasureTheory
open scoped BigOperators
namespace MarkedSimpleWindows

def SmoothSimpleLower (s : ℝ) : Prop :=
  ∀ w : BHB.Weight, ∀ δ > (0 : ℝ), ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
    HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
      TMA.cw w.h T z * (if Zeta23.zeroMult z = 1 then (1 : ℝ) else 0)) v ∧
      (s*w.kap1 - δ) * TMA.Dsc T ≤ v

theorem repeatUpper_of_simple (rh : RiemannHypothesis) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hs : SmoothSimpleLower s) : SmoothRepeatUpper s := by
  intro η hη
  have hδ : 0 < η/3 := by positivity
  obtain ⟨w, hw, _⟩ := BHB.exists_weight hδ
  refine ⟨w.toHeightWeight, ?_⟩
  filter_upwards [hs w (η/3) hδ, Distinct855.mass rh w.toHeightWeight (η/3) hδ,
    eventually_gt_atTop (1 : ℝ)] with T ⟨sv,hsv,hlo⟩ ⟨mv,hmv,hhi⟩ hT
  have hds : 0 ≤ TMA.Dsc T := by
    unfold TMA.Dsc
    positivity [Real.log_pos hT]
  have hm : mv ≤ (w.kap1+η/3) * TMA.Dsc T := by
    have h := (abs_le.mp hhi).2
    change mv - w.kap1 * 1 * TMA.Dsc T ≤ η / 3 * TMA.Dsc T at h
    linarith
  refine ⟨mv-sv, (hmv.sub hsv).congr_fun (fun z => ?_), ?_⟩
  · by_cases hz : Zeta23.zeroMult z = 1 <;> simp [repeatIndicator, hz]
  · have hcoef : w.kap1 + η / 3 - (s * w.kap1 - η / 3) ≤ 1-s+η := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hs1), mul_nonneg hs0 hδ.le]
    nlinarith only [hm,hlo,mul_le_mul_of_nonneg_right hcoef hds]
#print axioms repeatUpper_of_simple
end MarkedSimpleWindows
end
