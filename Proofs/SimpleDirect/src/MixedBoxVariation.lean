/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Uniform bounded variation of the genuine sharp constant and affine boxes.
   The jumps at the two edges are included explicitly. -/
import MixedSliceVariation

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace FortyBoxPhysicalWords

def variationBound (f : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ (n : ℕ) (u : ℕ → ℝ), Monotone u →
    ∑ i ∈ Finset.range n, |f (u (i+1))-f (u i)| ≤ B

theorem variationBound.toVariation {f : ℝ → ℝ} {B : ℝ} (h : variationBound f B) :
    eVariationOn f (Set.Ici 0) ≤ ENNReal.ofReal B := by
  apply iSup_le
  rintro ⟨n,u,hu,hs⟩
  simp only [edist_dist,Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h n u hu)

theorem variationBound.mono {f : ℝ → ℝ} {A B : ℝ} (h : variationBound f A) (hab : A≤B) :
    variationBound f B := fun n u hu => (h n u hu).trans hab

theorem variationBound.scale {f : ℝ → ℝ} {A : ℝ} (h : variationBound f A) (k : ℝ) :
    variationBound (fun x => k*f x) (|k| * A) := by
  intro n u hu
  simp_rw [← mul_sub,abs_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h n u hu) (abs_nonneg _)

theorem variationBound.add {f g : ℝ → ℝ} {A B : ℝ} (hf : variationBound f A) (hg : variationBound g B) :
    variationBound (fun x => f x+g x) (A+B) := by
  intro n u hu
  calc
    _ ≤ ∑ i ∈ Finset.range n, (|f (u (i+1))-f (u i)|+|g (u (i+1))-g (u i)|) := by
      apply Finset.sum_le_sum
      intro i _
      rw [show f (u (i+1))+g (u (i+1))-(f (u i)+g (u i)) =
        (f (u (i+1))-f (u i))+(g (u (i+1))-g (u i)) by ring]
      exact abs_add_le _ _
    _ ≤ A+B := by rw [Finset.sum_add_distrib]; exact add_le_add (hf n u hu) (hg n u hu)

theorem variationBound.comp_mono {f g : ℝ → ℝ} {A : ℝ} (hf : variationBound f A) (hg : Monotone g) :
    variationBound (fun x=>f (g x)) A := fun n u hu => hf n (g ∘ u) (hg.comp hu)

theorem unit_monotone_variation {f : ℝ → ℝ} (hf : Monotone f) (hr : ∀ x, 0≤f x ∧ f x≤1) :
    variationBound f 1 := by
  intro n u hu
  have e (i : ℕ) : |f (u (i+1)) - f (u i)| = f (u (i+1))-f (u i) :=
    abs_of_nonneg (sub_nonneg.mpr (hf (hu (Nat.le_succ i))))
  simp_rw [e]
  have tel : (∑ i ∈ Finset.range n, (f (u (i+1))-f (u i))) = f (u n)-f (u 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  rw [tel]
  linarith [(hr (u n)).2,(hr (u 0)).1]

def step (a t : ℝ) : ℝ := if a≤t then 1 else 0

theorem step_variation (a : ℝ) : variationBound (step a) 1 := by
  apply unit_monotone_variation
  · intro x y h
    unfold step
    split_ifs <;> grind
  · intro x; unfold step; split_ifs <;> norm_num

def clippedCoordinate (c : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (40*t-((c/2:ℕ):ℝ)))

theorem coordinate_variation (c : ℕ) : variationBound (clippedCoordinate c) 1 := by
  apply unit_monotone_variation
  · intro x y h
    exact max_le_max_left _ (min_le_min_left _ (by linarith))
  · intro t; exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem taperStep (c : ℕ) (t : ℝ) :
    taper c t = if c%2=0 then step (left c) t + (-1)*step (right c) t
      else clippedCoordinate c t + (-(M40Ordinary.center (c/2):ℝ))*step (left c) t +
        ((M40Ordinary.center (c/2):ℝ)-1)*step (right c) t := by
  have hab : left c ≤ right c := by unfold left right; linarith
  by_cases hlo : left c ≤ t
  · by_cases hhi : right c ≤ t
    · have h : 1 ≤ 40*t-((c/2:ℕ):ℝ) := by unfold right at hhi; linarith
      rw [taper,Set.indicator_of_notMem (show t ∉ Set.Ico (left c) (right c) from fun k => not_lt.mpr hhi k.2)]
      simp only [step,if_pos hhi,if_pos hlo,clippedCoordinate,min_eq_left h,max_eq_right zero_le_one]
      split_ifs <;> ring
    · have h : 0 ≤ 40*t-((c/2:ℕ):ℝ) := by unfold left at hlo; linarith
      have h' : 40*t-((c/2:ℕ):ℝ) ≤ 1 := by unfold right at hhi; linarith
      rw [taper,Set.indicator_of_mem (show t ∈ Set.Ico (left c) (right c) from ⟨hlo,lt_of_not_ge hhi⟩)]
      simp only [step,if_neg hhi,if_pos hlo,clippedCoordinate,min_eq_right h',max_eq_right h,affine]
      split_ifs <;> ring
  · have hhi : ¬ right c ≤ t := fun h => hlo (hab.trans h)
    have h : 40*t-((c/2:ℕ):ℝ) ≤ 0 := by unfold left at hlo; linarith
    rw [taper,Set.indicator_of_notMem (show t ∉ Set.Ico (left c) (right c) from fun k => hlo k.1)]
    simp only [step,if_neg hhi,if_neg hlo,clippedCoordinate,min_eq_right (h.trans zero_le_one),max_eq_left h]
    split_ifs <;> ring

def taperBudget (c : ℕ) : ℝ := 2+|(M40Ordinary.center (c/2):ℝ)|+|(M40Ordinary.center (c/2):ℝ)-1|
theorem taperVariation (c : ℕ) : variationBound (taper c) (taperBudget c) := by
  by_cases he : c%2=0
  · have H := (step_variation (left c)).add ((step_variation (right c)).scale (-1))
    convert H.mono (B:=taperBudget c) (by unfold taperBudget; norm_num; linarith [abs_nonneg (M40Ordinary.center (c/2):ℝ),abs_nonneg ((M40Ordinary.center (c/2):ℝ)-1)]) using 1
    funext t
    rw [taperStep,if_pos he]
  · let d := (M40Ordinary.center (c/2):ℝ)
    have H := ((coordinate_variation c).add ((step_variation (left c)).scale (-d))).add
        ((step_variation (right c)).scale (d-1))
    convert H.mono (B:=taperBudget c) (by dsimp [taperBudget,d]; rw [abs_neg]; linarith) using 1
    funext t
    rw [taperStep,if_neg he]

#print axioms taperVariation
end FortyBoxPhysicalWords
end
