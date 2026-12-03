/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Collisions and prime powers in actual words. This transport uses Knausgård's
   localized sharp-word remainder, with the marked detector's diagonal Gram. -/
import MixedPhysicalUnit
import MixedPhysicalWords

noncomputable section
open MeasureTheory Filter Topology Distinct67
open scoped BigOperators
namespace FortyBoxMarked.Mixed

/-- Kernel-to-actual-word transport. The bound on the sharp remainder comes
from the unmarked RH mean value theorem, independent of the marked detector. -/
theorem physicalWord_of_terms (rh : RiemannHypothesis) (wt : BHB.Weight)
    (A : Word) (hA : A.Regular) (hlen : A.len ≤ 1) {ψ : ℝ} (hψ : 0 < ψ) (hs : ψ < 1)
    (X : ℝ → ℂ → ℂ) {G : ℝ}
    (hG : MomentLimit wt.toHeightWeight (fun T z => (X T z * star (X T z)).re) G)
    (v : ℕ → ℝ)
    (hterms : ∀ r ∈ Finset.range (WPB.wordDeg A+1), MomentLimit wt.toHeightWeight
      (fun T z => (X T z * star (WPD.Xpoly (WPD.kernCoef r ((A.kern.dilate ψ).f r) T) z)).re) (v r)) :
    MomentLimit wt.toHeightWeight (fun T z => (X T z * star (A.eval ψ T z)).re)
      (∑ r ∈ Finset.range (WPB.wordDeg A+1), v r) := by
  have hk := WPD.DeltaAux.sharp_hasKernel hψ hs.le A hA hlen
  have hL : (WPD.DeltaAux.sharpPoly ψ A).len < 1 := by
    change ψ*A.len < 1; nlinarith
  have hz := mean_value_b rh wt.toHeightWeight _ _ 0 0 _ _ hk hk Kern.regular_zero Kern.regular_zero hL hL
  rw [pairing_zero_left] at hz
  have sharp := WPD.DeltaAux.cross_zero wt.toHeightWeight hG hz
  have comb := (MomentLimit.sum _ hterms).add sharp
  rw [add_zero] at comb
  apply WPD.DeltaAux.momentLimit_congr_ev _ comb
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT z
  rw [WPD.DeltaAux.eval_decomp hT hψ A hA z,star_add,star_sum,mul_add,Finset.mul_sum,
    Complex.add_re,Complex.re_sum]

def labelIntegral (l : Label) (P : Polynomial ℝ) (θ : ℝ) (d : ℕ)
    (K : (Fin d → ℝ) → ℝ) : ℝ :=
  (d.factorial:ℝ)⁻¹*∑ r ∈ Finset.range 3, (r.factorial:ℝ)⁻¹*
    ∫ x in Set.Ici (0:Fin (d+r) → ℝ), weightedGr l P θ K r x

/-- An explicit marked physical kernel formula for a full prime word. The
Gram hypothesis is exactly the diagonal of the separate marked Gram family. -/
theorem physicalWord (rh : RiemannHypothesis) (wt : BHB.Weight)
    (l : Label) (P : Polynomial ℝ) (hP : P.eval 0=0) (A : Word) (hA : A.Regular) (hl : A.len≤1)
    {θ ψ : ℝ} (hθ : 0<θ) (ht : θ<1/2) (hψ : 0<ψ) (hs : ψ<1) {G : ℝ}
    (hG : MomentLimit wt.toHeightWeight (fun T z =>
      (physicalDetector l P θ T z * star (physicalDetector l P θ T z)).re) G)
    (cond : ∀ d ∈ Finset.range (WPB.wordDeg A+1), ∃ R M,
      ∀ᶠ T : ℝ in atTop, WPD.CondN ψ R M T (WPD.kernCoef d ((A.kern.dilate ψ).f d) T)) :
    MomentLimit wt.toHeightWeight (fun T z =>
      (physicalDetector l P θ T z * star (A.eval ψ T z)).re)
      (∑ d ∈ Finset.range (WPB.wordDeg A+1), labelIntegral l P θ d ((A.kern.dilate ψ).f d)) := by
  apply physicalWord_of_terms rh wt A hA hl hψ hs _ hG
  intro d hd
  obtain ⟨R,M,hcond⟩ := cond d hd
  have hk := WPB.word_kern_dilate_regular ψ hψ A hA
  exact physicalKernelMoment rh wt l P hP hθ ht hψ hs R M d _ (hk.reg d) (hk.symm d) hcond

#print axioms physicalWord
end FortyBoxMarked.Mixed
end
