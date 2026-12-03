/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Uniform variation in one moving coordinate of the symmetrized cubic kernel. -/
import FrontierLetterBV
import FrontierPhysicalKernels
noncomputable section
open MeasureTheory Filter Topology Distinct67
open scoped BigOperators
namespace FrontierWords
open FortyBoxPhysicalWords (variationBound)
def spectator (a b:ℕ) (s t:ℝ) := taper a s*taper b t+taper a t*taper b s
theorem spectator_abs (a b:ℕ) (s t:ℝ) : |spectator a b s t|≤2*(taperSup a*taperSup b) := by
  calc
    _≤|taper a s*taper b t|+|taper a t*taper b s|:=abs_add_le _ _
    _≤taperSup a*taperSup b+taperSup a*taperSup b := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul (sup_bound a _) (sup_bound b _) (abs_nonneg _) (sup_nonneg a))
        (mul_le_mul (sup_bound a _) (sup_bound b _) (abs_nonneg _) (sup_nonneg a))
    _=_ := by ring

theorem tripleSlice {ψ:ℝ} (hψ:0<ψ) (a b c:ℕ) :
    ∃ L : ℝ, 0≤L ∧ ∀ v : Fin 2→ℝ,
      eVariationOn (fun t=>((word [a,b,c]).kern.dilate ψ).f 3 (Fin.cons t v)) (Set.Ici 0)≤ENNReal.ofReal L := by
  let B (x y z:ℕ):=2*(taperSup y*taperSup z)*taperBudget x
  have hn (x y z:ℕ):0≤B x y z := by
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sup_nonneg y) (sup_nonneg z))) (budget_pos x)
  let L:=|ψ⁻¹^3| *(B a b c+B b a c+B c a b)
  refine ⟨L,mul_nonneg (abs_nonneg _) (add_nonneg (add_nonneg (hn _ _ _) (hn _ _ _)) (hn _ _ _)),?_⟩
  intro v
  let s:=v 0/ψ
  let r:=v 1/ψ
  have mono : Monotone (fun t : ℝ=>t/ψ) := fun x y h=>div_le_div_of_nonneg_right h hψ.le
  have hv (x y z:ℕ) :
      variationBound (fun t=>spectator y z s r*taper x (t/ψ)) (B x y z) := by
    exact (((taperVariation x).comp_mono mono).scale (spectator y z s r)).mono
      (mul_le_mul_of_nonneg_right (spectator_abs y z _ _) (budget_pos x))
  have hsum:=(((hv a b c).add (hv b a c)).add (hv c a b)).scale (ψ⁻¹^3)
  convert hsum.toVariation using 2
  funext t
  rw [kernel_three]
  have hv2 : Fin.cons (α:=fun _ : Fin 3=>ℝ) t v (2:Fin 3) = v 1 := rfl
  simp [Kern.dilate,WPB.WK.single_f_self,FrontierMarked.triple,spectator,s,r,hv2]
  ring_nf <;> simp

#print axioms tripleSlice
end FrontierWords
end
