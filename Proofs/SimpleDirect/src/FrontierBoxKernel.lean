/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Physical ten-bin localizer windows and their exact overlap kernel. -/
import FrontierHatWords

noncomputable section
open MeasureTheory Distinct67
open scoped BigOperators
namespace FrontierBoxKernel

def left (i : Fin 10) : ℝ := -1/2 + (i:ℝ)/10
def right (i : Fin 10) : ℝ := left i + 1/10
def interval (i : Fin 10) := Set.Icc (left i) (right i)
def g (i : Fin 10) := Set.indicator (interval i) (1 : ℝ → ℂ)

def win (i : Fin 10) : Window where
  g := g i
  supp := by
    intro z hz
    have h : z ∈ interval i := by by_contra hn; exact hz (Set.indicator_of_notMem hn _)
    have hn : (i:ℝ) ≤ 9 := by exact_mod_cast (show i.val ≤ 9 by omega)
    have hn' : (0:ℝ) ≤ i := by positivity
    rcases h with ⟨ha,hb⟩
    dsimp [left,right] at ha hb
    rw [abs_le]; constructor <;> linarith
  bv := WPA.bv_indicator_Icc _ _
  meas := measurable_const.indicator measurableSet_Icc

theorem area (i : Fin 10) : cvec win i = ((1/10:ℝ):ℂ) := by
  change (∫ z, (Set.Icc (left i) (right i)).indicator (fun _ => (1:ℂ)) z) = _
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, Complex.real_smul, mul_one]
  congr 1
  unfold right
  rw [max_eq_left (by linarith)]
  ring

def overlap (i j : Fin 10) (v : ℝ) : ℝ := max 0 (min (right i) (right j + v) - max (left i) (left j + v))

theorem overlap_eq (i j : Fin 10) (v : ℝ) :
    (∫ z, (win i).g z * star ((win j).g (z-v))) = ((overlap i j v:ℝ):ℂ) := by
  have hp : (fun z => (win i).g z * star ((win j).g (z-v))) =
      (interval i ∩ Set.Icc (left j+v) (right j+v)).indicator (fun _ => (1:ℂ)) := by
    funext z
    have eq : z-v ∈ interval j ↔ z ∈ Set.Icc (left j+v) (right j+v) := by
      change _ ≤ _ ∧ _ ≤ _ ↔ _ ≤ _ ∧ _ ≤ _
      constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
    change (interval i).indicator (1 : ℝ → ℂ) z * star ((interval j).indicator (1 : ℝ → ℂ) (z-v)) = _
    by_cases ha : z ∈ interval i <;> by_cases hb : z ∈ Set.Icc (left j+v) (right j+v) <;>
      simp [Set.indicator, ha, hb, eq]
  rw [hp]
  unfold interval overlap
  rw [Set.Icc_inter_Icc, integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc,Complex.real_smul,mul_one,max_comm]

theorem overlap_tent (i j : Fin 10) (v : ℝ) :
    100 * overlap i j v = 10 * max 0 (1-|10*v-((i:ℝ)-j)|) := by
  unfold overlap right left
  by_cases h : 10*v ≤ (i:ℝ)-j
  · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith), max_eq_left (a:=-1/2+(i:ℝ)/10) (by linarith)]
    by_cases h' : 1 + 10*v-((i:ℝ)-j) ≥ 0
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), min_eq_left (by linarith), max_eq_right (a:=-1/2+(i:ℝ)/10) (by linarith)]
    by_cases h' : 1 - (10*v-((i:ℝ)-j)) ≥ 0
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring

#print axioms overlap_tent
#print axioms overlap_eq
end FrontierBoxKernel
end
