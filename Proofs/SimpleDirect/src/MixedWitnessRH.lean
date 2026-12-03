/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Actual zero-index mixed moments for all entries of the released table. -/
import MixedWitnessIndices
import GramDiagonalMoment

noncomputable section
open Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed
namespace FortyBoxPhysicalWords
open M40FullTable FortyBoxGram.Physical

theorem native_marked_word_RH (rh : RiemannHypothesis) (wt : BHB.Weight) (l : Label)
    (hl : ValidLabel l) (w : M40Ordinary.Word) (hw : w∈M40Ordinary.words) (n : ℕ) :
    MomentLimit wt.toHeightWeight (fun T z=>(physicalDetector l (X^(n+1)) (M40Mixed.θ:ℝ) T z *
      star ((word w).eval (M40Ordinary.psi:ℝ) T z)).re) (M40Mixed.mixed (listOfLabel l) (n+1) w:ℝ) := by
  have ht : (0:ℝ)<(M40Mixed.θ:ℝ) := by norm_num [M40Mixed.θ,M40Ordinary.psi]
  have hb : (M40Mixed.θ:ℝ)<1/2 := by norm_num [M40Mixed.θ,M40Ordinary.psi]
  obtain ⟨G,hG⟩ := physical_diagonal_moment rh l hl n wt ht hb
  exact native_marked_word rh wt l w hw n hG

theorem selected_mixed_RH (rh : RiemannHypothesis) (wt : BHB.Weight) (j : J) (k : N) :
    MomentLimit wt.toHeightWeight (fun T z=>(selectedDetector j T z*
      star ((FortyBoxPhysicalWords.word (M40FullTable.word k)).eval (M40Ordinary.psi:ℝ) T z)).re)
      (M40FullTable.C j k:ℝ) := by
  obtain ⟨hv,hp⟩ := rows_valid j
  obtain ⟨e,hl⟩ := read_valid _ hv
  have hn : (label j).2-1+1=(label j).2 := by omega
  have H := native_marked_word_RH rh wt _ hl (M40FullTable.word k) (selected_word k) ((label j).2-1)
  simpa only [selectedDetector,M40FullTable.C,e,hn] using H

#print axioms native_marked_word_RH
#print axioms selected_mixed_RH
end FortyBoxPhysicalWords
end
