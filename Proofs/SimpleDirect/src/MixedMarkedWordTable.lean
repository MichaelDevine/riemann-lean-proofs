/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Native physical mixed-moment table for all marks, every monomial and
   every one of the 1,661 selected forty-box words. -/
import MixedBoxAssembly
import MixedMarkedNativeBoxes
import MixedMarkedUnitTable

noncomputable section
open MeasureTheory Distinct67 Polynomial
namespace FortyBoxPhysicalWords
open FortyBoxMarked FortyBoxMarked.Mixed

theorem empty_detector (P : Polynomial ℝ) (θ T : ℝ) (z : ℂ) :
    physicalDetector .empty P θ T z = detector P θ T z := by
  simp [physicalDetector,detector,Distinct67.Bmol,LowBand.bcoefP,Label.weight]

theorem native_marked_word (rh : RiemannHypothesis) (wt : BHB.Weight) (l : Label)
    (w : M40Ordinary.Word) (hw : w∈M40Ordinary.words) (n : ℕ) {G : ℝ}
    (hG : MomentLimit wt.toHeightWeight (fun T z => (physicalDetector l (X^(n+1)) (M40Mixed.θ:ℝ) T z *
      star (physicalDetector l (X^(n+1)) (M40Mixed.θ:ℝ) T z)).re) G) :
    MomentLimit wt.toHeightWeight (fun T z=>(physicalDetector l (X^(n+1)) (M40Mixed.θ:ℝ) T z *
      star ((word w).eval (M40Ordinary.psi:ℝ) T z)).re) (M40Mixed.mixed (listOfLabel l) (n+1) w:ℝ) := by
  cases w with
  | empty =>
    cases l with
    | empty => simpa only [empty_detector,listOfLabel] using all_native rh wt .empty hw n
    | one a => simpa [word,Word.eval,listOfLabel] using markedMeanOne rh wt a n
    | two a b => simpa [word,Word.eval,listOfLabel] using markedMeanTwo rh wt a b n
  | one a =>
    have H := markedOneBox rh wt l a n hw hG
    rw [← oneRow_eval a l n]
    convert H using 2
    change cell a (oneRow l n)=cell a _
    unfold cell
    apply intervalIntegral.integral_congr
    intro x hx
    have hl : left a≤right a := by unfold left right; linarith
    rw [Set.uIcc_of_le hl] at hx
    dsimp only
    rw [formOne_row _ _ _ ((show 0≤left a by unfold left; positivity).trans hx.1)]
  | two a b =>
    have H := markedTwoBox rh wt l a b n hw hG
    have hv : a<80 ∧ b<80 ∧ a/2+b/2+2≤40 := of_decide_eq_true (listedValid hw)
    rw [← twoRow_eval a b hv.1 hv.2.1 l n]
    convert H using 2
    exact box_congr fun x y hx hy => (formTwo_row l n x y hx hy).symm

#print axioms native_marked_word
end FortyBoxPhysicalWords
end
