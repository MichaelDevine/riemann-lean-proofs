/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Actual prime-polynomial words for the ten-bin certificate. -/
import FrontierWordIndex
import LocalisedPublic
noncomputable section
open MeasureTheory Filter Topology Distinct67 Polynomial
open scoped BigOperators
namespace FrontierWords
def left (c : ℕ) : ℝ := ((c/2 : ℕ):ℝ)/10
def right (c : ℕ) : ℝ := (((c/2 : ℕ):ℝ)+1)/10
def affine (c : ℕ) (t : ℝ) : ℝ :=
  if c%2=0 then 1 else 10*t-((c/2 : ℕ):ℝ)-(center (c/2):ℝ)
def taper (c : ℕ) : ℝ → ℝ := (Set.Ico (left c) (right c)).indicator (affine c)
def letter (c : ℕ) : Letter := .J (taper c) (right c)
def word : List ℕ → Word
  | [] => 0
  | c::cs => letter c ::ₘ word cs

theorem supports (c : ℕ) (x : ℝ) (hx : taper c x ≠ 0) :
    left c ≤ x ∧ x < right c := by
  by_contra h
  exact hx (Set.indicator_of_notMem (show x ∉ Set.Ico (left c) (right c) from h) _)

theorem affine_continuous (c : ℕ) : Continuous (affine c) := by
  unfold affine
  split_ifs <;> fun_prop

theorem taperRegular (c : ℕ) : FnRegular (fun u : Fin 1 → ℝ => taper c (u 0)) := by
  let a := left c
  let b := right c
  have ha : 0 ≤ a := by dsimp [a,left]; positivity
  have H := affine_continuous c
  have B := isCompact_Icc (a:=a) (b:=b)
  obtain ⟨M,hM⟩ := B.exists_bound_of_continuousOn H.continuousOn
  have Hσ : Measurable (taper c) := H.measurable.indicator measurableSet_Ico
  refine ⟨Hσ.comp (measurable_pi_apply 0),⟨max M 0,?_⟩,⟨b,?_⟩,?_⟩
  · intro u
    by_cases h : u 0 ∈ Set.Ico a b
    · have hm := hM (u 0) ⟨h.1,h.2.le⟩
      rw [Real.norm_eq_abs] at hm
      rw [taper,Set.indicator_of_mem h]
      exact hm.trans (le_max_left _ _)
    · rw [taper,Set.indicator_of_notMem h,abs_zero]
      exact le_max_right _ _
  · intro u hu i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    have h := supports c _ hu
    exact ⟨ha.trans h.1,h.2.le⟩
  · have aecont : ∀ᵐ x ∂(volume:Measure ℝ), ContinuousAt (taper c) x := by
      have hna : ∀ᵐ x ∂(volume:Measure ℝ), x ≠ a := by rw [ae_iff]; simpa only [not_not,Set.setOf_eq_eq_singleton] using measure_singleton (μ:=volume) a
      have hnb : ∀ᵐ x ∂(volume:Measure ℝ), x ≠ b := by rw [ae_iff]; simpa only [not_not,Set.setOf_eq_eq_singleton] using measure_singleton (μ:=volume) b
      filter_upwards [hna,hnb] with x hx hy
      rcases lt_or_gt_of_ne hx with hx|hx
      · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds hx] with y h
        exact Set.indicator_of_notMem (fun hm : y ∈ Set.Ico a b => (not_le.mpr h) hm.1) _
      · rcases lt_or_gt_of_ne hy with hy|hy
        · apply H.continuousAt.congr_of_eventuallyEq
          filter_upwards [lt_mem_nhds hx,gt_mem_nhds hy] with y h k
          exact Set.indicator_of_mem (show y ∈ Set.Ico a b from ⟨h.le,k⟩) _
        · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
          filter_upwards [lt_mem_nhds hy] with y h
          exact Set.indicator_of_notMem (fun hm : y ∈ Set.Ico a b => (not_lt.mpr h.le) hm.2) _
    have heval := Measure.quasiMeasurePreserving_eval (fun _ : Fin 1 => (volume:Measure ℝ)) (0:Fin 1)
    exact (heval.ae aecont).mono fun u hu => hu.comp (continuous_apply (0:Fin 1)).continuousAt

theorem letterRegular {c : ℕ} (hc : c < 20) : (letter c).Regular := by
  have hn : c/2 < 10 := by omega
  have H : ((c/2:ℕ):ℝ) + 1 ≤ 10 := by exact_mod_cast (show c/2+1≤10 by omega)
  change 0 < right c ∧ right c ≤ 1 ∧ _ ∧ _
  refine ⟨by unfold right; positivity, by unfold right; linarith, taperRegular c,?_⟩
  intro x hx
  have h := supports c x hx
  exact ⟨(show 0 ≤ left c by unfold left; positivity).trans h.1,h.2.le⟩

theorem word_len (w : List ℕ) : (word w).len=(cost w:ℝ)/10 := by
  induction w with
  | nil => simp [word,Word.len,cost]
  | cons c cs ih =>
    have h : (word (c::cs)).len=right c+(word cs).len := by
      simp [word,Word.len,letter,Letter.len]
    rw [h,ih]
    simp [cost,weight,right]; ring

theorem regular_word (w:List ℕ) (h:∀c∈w,c<20) : (word w).Regular := by
  induction w with
  | nil => simp [word,Word.Regular]
  | cons c cs ih =>
    have hc := letterRegular (h c (by simp))
    have hw := ih (fun i hi=>h i (by simp [hi]))
    simpa [word,Word.Regular] using And.intro hc hw

theorem admissible {w:List ℕ} (hw:w∈words) : (word w).Regular ∧ (word w).len≤1 := by
  have h := listed_valid hw
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨regular_word _ h.1,?_⟩
  rw [word_len]
  have hcost : (cost w:ℝ)≤10 := by exact_mod_cast h.2
  linarith
end FrontierWords
end
