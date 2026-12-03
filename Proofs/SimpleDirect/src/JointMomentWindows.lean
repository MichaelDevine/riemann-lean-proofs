/- Michael Devine <mike@circumjovial.com> · https://circumjovial.com
   Combining localized moment inequalities before passing to sharp height windows.
   Apache-2.0. -/
import PublicLayer037
import SharedSmoothWindowBridge
import SharedDistinctWindows

noncomputable section
open Filter Distinct67
namespace JointMomentWindows

/-- An aggregate test with a known mean and a nonnegative remainder gives
the simple-index lower bound for each smooth weight. -/
theorem simple_of_minorant {s : ℝ}
    (h : ∀ w : BHB.Weight, ∃ (a : ℝ) (f : ℝ → ℂ → ℝ), s ≤ a ∧
      MomentLimit w.toHeightWeight f a ∧ MomentNonneg w.toHeightWeight
        (fun T z => (if Zeta23.zeroMult z = 1 then (1 : ℝ) else 0) - f T z)) :
    MarkedSimpleWindows.SmoothSimpleLower s := by
  intro w δ hδ
  obtain ⟨a, f, ha, hf, hgap⟩ := h w
  have he : 0 < δ/2 := half_pos hδ
  filter_upwards [hf _ he, hgap _ he, eventually_ge_atTop (1 : ℝ)] with T ⟨u, hu, heu⟩ ⟨v, hv, hev⟩ hT
  refine ⟨u+v, (hu.add hv).congr_fun (fun z => ?_), ?_⟩
  · ring
  · have lo := (abs_le.mp heu).1
    change -(δ / 2 * TMA.Dsc T) ≤ u - w.kap1 * a * TMA.Dsc T at lo
    have hk : 0 ≤ w.kap1 := TMA.T12.kap1_nonneg w.toHeightWeight
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hk) (dsc_nonneg_of_one_le hT)
    nlinarith only [lo, hev, ht]

/-- Bounding a retained multiplicity cost with an aggregate majorant uses
the same moment-limit and positivity interface as the simple track. -/
theorem cost_of_majorant {lam c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (h : ∀ w : BHB.Weight, ∃ (a : ℝ) (f : ℝ → ℂ → ℝ), a ≤ c ∧
      MomentLimit w.toHeightWeight f a ∧ MomentNonneg w.toHeightWeight
        (fun T z => f T z - MarkedDistinctWindows.cost lam (Zeta23.zeroMult z))) :
    MarkedDistinctWindows.SmoothCostUpper lam c := by
  intro η hη
  have he : 0 < η/3 := by positivity
  obtain ⟨w, hw, _⟩ := BHB.exists_weight he
  obtain ⟨a, f, ha, hf, hgap⟩ := h w
  refine ⟨w.toHeightWeight, ?_⟩
  filter_upwards [hf _ he, hgap _ he, eventually_gt_atTop (1 : ℝ)] with T ⟨u, hu, heu⟩ ⟨v, hv, hev⟩ hT
  refine ⟨u-v, (hu.sub hv).congr_fun (fun z => ?_), ?_⟩
  · ring
  · have hi := (abs_le.mp heu).2
    change u - w.kap1 * a * TMA.Dsc T ≤ η / 3 * TMA.Dsc T at hi
    have coef : w.kap1 * c + 2*(η/3) ≤ c + η := by
      nlinarith only [mul_le_mul_of_nonneg_right hw hc, mul_le_mul_of_nonneg_right hc1 he.le]
    have hd := dsc_nonneg_of_one_le hT.le
    have hk : 0 ≤ w.kap1 := TMA.T12.kap1_nonneg w.toHeightWeight
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hk) hd
    nlinarith only [hi, hev, ht, mul_le_mul_of_nonneg_right coef hd]

#print axioms simple_of_minorant
#print axioms cost_of_majorant
end JointMomentWindows
end
