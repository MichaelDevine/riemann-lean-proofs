/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The ten-bin scalar moments follow from a change of bandwidth in the proven forty-bin integrals. -/
import FrontierWords
import OrdinaryScalarLetters

noncomputable section
open MeasureTheory
namespace FrontierWords

def scaled (p : ℝ) (c : ℕ) (x : ℝ) := p⁻¹ * taper c (x/p)
def density (p : ℝ) (c : ℕ) (x : ℝ) := x * scaled p c x
def crossDensity (p : ℝ) (a b : ℕ) (x : ℝ) := x * scaled p a x * scaled p b x
def covariance (a b : ℕ) : ℚ := 16 * FortyBoxPhysicalWords.nativeCov a b
def deletion (a : ℕ) : ℚ := 16 * M40Ordinary.deletionMoment a

theorem taper_quarter (c : ℕ) (t : ℝ) : taper c t = FortyBoxPhysicalWords.taper c (t/4) := by
  have mem : t ∈ Set.Ico (left c) (right c) ↔
      t/4 ∈ Set.Ico (FortyBoxPhysicalWords.left c) (FortyBoxPhysicalWords.right c) := by
    simp only [Set.mem_Ico, left, right, FortyBoxPhysicalWords.left, FortyBoxPhysicalWords.right]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  by_cases h : t ∈ Set.Ico (left c) (right c)
  · rw [taper,Set.indicator_of_mem h,FortyBoxPhysicalWords.taper,Set.indicator_of_mem (mem.mp h)]
    simp only [affine,FortyBoxPhysicalWords.affine,center,M40Ordinary.center]
    split_ifs <;> ring
  · rw [taper,Set.indicator_of_notMem h,FortyBoxPhysicalWords.taper,Set.indicator_of_notMem (mt mem.mpr h)]

theorem scaled_quarter (p : ℝ) (c : ℕ) (x : ℝ) :
    scaled p c x = 4 * FortyBoxPhysicalWords.scaled (4*p) c x := by
  rw [scaled,FortyBoxPhysicalWords.scaled,taper_quarter,show (x/p)/4=x/(4*p) by ring]
  simp [mul_inv_rev]; ring

theorem density_quarter (p : ℝ) (c : ℕ) : density p c =
    fun x => 4 * FortyBoxPhysicalWords.density (4*p) c x := by
  funext x; unfold density FortyBoxPhysicalWords.density; rw [scaled_quarter]; ring

theorem cross_quarter (p : ℝ) (a b : ℕ) : crossDensity p a b =
    fun x => 16 * FortyBoxPhysicalWords.crossDensity (4*p) a b x := by
  funext x; simp only [crossDensity,FortyBoxPhysicalWords.crossDensity,scaled_quarter]; ring

theorem density_int {p : ℝ} (hp : 0<p) (c : ℕ) : Integrable (density p c) := by
  rw [density_quarter]; exact (FortyBoxPhysicalWords.density_int (show 0<4*p by positivity) c).const_mul 4

theorem cross_int {p : ℝ} (hp : 0<p) (a b : ℕ) : Integrable (crossDensity p a b) := by
  rw [cross_quarter]; exact (FortyBoxPhysicalWords.crossDensity_int (show 0<4*p by positivity) a b).const_mul 16

theorem density_moment {p : ℝ} (hp : 0<p) (a : ℕ) :
    (∫ x in Set.Ici (0:ℝ), density p a x) = p*(deletion a:ℝ) := by
  rw [density_quarter,integral_const_mul,FortyBoxPhysicalWords.scaled_deletion (show 0<4*p by positivity)]
  unfold deletion; push_cast; ring

theorem cross_moment {p : ℝ} (hp : 0<p) (a b : ℕ) :
    (∫ x in Set.Ici (0:ℝ), crossDensity p a b x) = (covariance a b:ℝ) := by
  rw [cross_quarter,integral_const_mul,FortyBoxPhysicalWords.scaled_cov (show 0<4*p by positivity)]
  unfold covariance; push_cast; rfl

open Distinct67 in
theorem ordinate_moment (rh : RiemannHypothesis) (h : TMA.HeightWeight) (i j : Fin 318) :
    MomentLimit h (fun T z => (((word (indexedWord i)).eval (psi:ℝ) T z) *
      star ((word (indexedWord j)).eval (psi:ℝ) T z)).re)
      (pairing ((word (indexedWord i)).kern.dilate (psi:ℝ))
        ((word (indexedWord j)).kern.dilate (psi:ℝ))) := by
  obtain ⟨ri,li⟩ := admissible (indexedWord_mem i)
  obtain ⟨rj,lj⟩ := admissible (indexedWord_mem j)
  exact word_mean rh h (by norm_num [psi]) (by norm_num [psi]) _ _ ri rj li lj

end FrontierWords
end
