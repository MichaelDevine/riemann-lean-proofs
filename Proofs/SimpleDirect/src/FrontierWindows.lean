/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The selected ten-bin simple-zero averages and their height windows. -/
import FrontierClusters
import JointStratumWindows
noncomputable section
open Distinct67 Filter Topology FortyBoxProjection
open scoped BigOperators
namespace FrontierClusters

theorem word_zero (T : ℝ) (z : ℂ) : W 0 T z = 1 := by
  have e : FrontierWords.indexedWord 0 = [] := by decide +kernel
  simp [W,e,FrontierWords.word,Word.eval]
theorem first_entry (w : TMA.HeightWeight) (T : ℝ) :
    S w T 0 0 = (∑' z : Zero, TMA.cw w.h T z * gate z)/mass w T := by
  unfold S avg term simplePart dot
  simp only [word_zero,star_one,mul_one,Complex.one_re]


export JointSmoothStrata (count_summable)
theorem smooth_of_clusters (rh : RiemannHypothesis) (p : ℝ)
    (h : ∀ (w : BHB.Weight) (t : ℕ→ℝ) (s : NN), Tendsto t atTop atTop →
      (∀ i j,Tendsto (fun n => S w.toHeightWeight (t n) i j) atTop (𝓝 (s i j))) → p ≤ s 0 0) :
    MarkedSimpleWindows.SmoothSimpleLower p := by
  intro w δ hδ
  let ε := δ/w.kap1
  have hk := kap_pos w.toHeightWeight
  have hε : 0 < ε := div_pos hδ hk
  have hl : ∀ᶠ T : ℝ in atTop, p-ε ≤ S w.toHeightWeight T 0 0 := by
    by_contra! bad
    have ex (n : ℕ) : ∃ T : ℝ, (n:ℝ)≤T ∧ S w.toHeightWeight T 0 0 < p-ε :=
      frequently_atTop.mp bad n
    choose t huge low using ex
    have ht : Tendsto t atTop atTop := tendsto_atTop_mono huge tendsto_natCast_atTop_atTop
    obtain ⟨s,φ,hφ,hs⟩ := extract rh w.toHeightWeight ht
    have hi : s 0 0 ≤ p-ε := le_of_tendsto (hs 0 0) (Eventually.of_forall fun n => (low (φ n)).le)
    have lo := h w (t ∘ φ) s (ht.comp hφ.tendsto_atTop) hs
    linarith only [lo,hi,hε]
  filter_upwards [hl,eventually_gt_atTop (1:ℝ)] with T hT ht
  have hmass := mass_pos w.toHeightWeight ht
  have hraw := (le_div_iff₀ hmass).mp ((first_entry w.toHeightWeight T) ▸ hT)
  refine ⟨_,(count_summable rh w.toHeightWeight (by linarith : 0<T)).hasSum,?_⟩
  convert hraw using 1
  unfold mass ε
  field_simp [hk.ne']
  <;> ring


theorem frozen_windows (rh : RiemannHypothesis)
    (h : ∀ (w : BHB.Weight) (t : ℕ→ℝ) (s : NN), Tendsto t atTop atTop →
      (∀ i j, Tendsto (fun n => S w.toHeightWeight (t n) i j) atTop (𝓝 (s i j))) →
        (7148799661/10000000000 : ℝ) ≤ s 0 0) :
    MarkedSimpleWindows.WindowFloor (7148799661/10000000000) id (fun T => 2*T) ∧
    MarkedSimpleWindows.WindowFloor (7148799661/10000000000) (fun _ => 0) id :=
  MarkedSimpleWindows.both_windows (by norm_num) (by norm_num)
    (MarkedSimpleWindows.repeatUpper_of_simple rh (by norm_num) (by norm_num)
      (smooth_of_clusters rh _ h))

#print axioms frozen_windows

end FrontierClusters
end
