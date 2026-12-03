/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Variation of the ten sharp affine bins at both endpoints. -/
import FrontierWords
import MixedSharpNative
noncomputable section
open MeasureTheory Filter Topology Distinct67
open scoped BigOperators
namespace FrontierWords
open FortyBoxPhysicalWords (variationBound step step_variation unit_monotone_variation)
def clippedCoordinate (c : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (10*t-((c/2:ℕ):ℝ)))

theorem coordinate_variation (c : ℕ) : variationBound (clippedCoordinate c) 1 := by
  apply unit_monotone_variation
  · intro x y h
    exact max_le_max_left _ (min_le_min_left _ (by linarith))
  · intro t; exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem taperStep (c : ℕ) (t : ℝ) :
    taper c t = if c%2=0 then step (left c) t + (-1)*step (right c) t
      else clippedCoordinate c t + (-(center (c/2):ℝ))*step (left c) t +
        ((center (c/2):ℝ)-1)*step (right c) t := by
  have hab : left c ≤ right c := by unfold left right; linarith
  by_cases hlo : left c ≤ t
  · by_cases hhi : right c ≤ t
    · have h : 1 ≤ 10*t-((c/2:ℕ):ℝ) := by unfold right at hhi; linarith
      rw [taper,Set.indicator_of_notMem (show t ∉ Set.Ico (left c) (right c) from fun k => not_lt.mpr hhi k.2)]
      simp only [step,if_pos hhi,if_pos hlo,clippedCoordinate,min_eq_left h,max_eq_right zero_le_one]
      split_ifs <;> ring
    · have h : 0 ≤ 10*t-((c/2:ℕ):ℝ) := by unfold left at hlo; linarith
      have h' : 10*t-((c/2:ℕ):ℝ) ≤ 1 := by unfold right at hhi; linarith
      rw [taper,Set.indicator_of_mem (show t ∈ Set.Ico (left c) (right c) from ⟨hlo,lt_of_not_ge hhi⟩)]
      simp only [step,if_neg hhi,if_pos hlo,clippedCoordinate,min_eq_right h',max_eq_right h,affine]
      split_ifs <;> ring
  · have hhi : ¬ right c ≤ t := fun h => hlo (hab.trans h)
    have h : 10*t-((c/2:ℕ):ℝ) ≤ 0 := by unfold left at hlo; linarith
    rw [taper,Set.indicator_of_notMem (show t ∉ Set.Ico (left c) (right c) from fun k => hlo k.1)]
    simp only [step,if_neg hhi,if_neg hlo,clippedCoordinate,min_eq_right (h.trans zero_le_one),max_eq_left h]
    split_ifs <;> ring

def taperBudget (c : ℕ) : ℝ := 2+|(center (c/2):ℝ)|+|(center (c/2):ℝ)-1|
theorem taperVariation (c : ℕ) : variationBound (taper c) (taperBudget c) := by
  by_cases he : c%2=0
  · have H := (step_variation (left c)).add ((step_variation (right c)).scale (-1))
    convert H.mono (B:=taperBudget c) (by unfold taperBudget; norm_num; linarith [abs_nonneg (center (c/2):ℝ),abs_nonneg ((center (c/2):ℝ)-1)]) using 1
    funext t
    rw [taperStep,if_pos he]
  · let d := (center (c/2):ℝ)
    have H := ((coordinate_variation c).add ((step_variation (left c)).scale (-d))).add
        ((step_variation (right c)).scale (d-1))
    convert H.mono (B:=taperBudget c) (by dsimp [taperBudget,d]; rw [abs_neg]; linarith) using 1
    funext t
    rw [taperStep,if_neg he]


def taperSup (c : ℕ) : ℝ := Classical.choose (taperRegular c).bdd
theorem sup_bound (c : ℕ) (x : ℝ) : |taper c x| ≤ taperSup c :=
  Classical.choose_spec (taperRegular c).bdd (fun _ => x)
theorem sup_nonneg (c:ℕ) : 0≤taperSup c := (abs_nonneg _).trans (sup_bound c 0)
theorem budget_pos (c : ℕ) : 0 ≤ taperBudget c := by unfold taperBudget; positivity
#print axioms taperVariation
end FrontierWords
end
