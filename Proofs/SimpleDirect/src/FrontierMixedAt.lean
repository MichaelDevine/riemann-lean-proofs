/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Physical and rational table APIs for the exact 146 by 318 certificate. -/
import FrontierMarkedTrace
import FrontierDetectors
import FrontierMixedTable
noncomputable section
open Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed FortyBoxPhysicalWords
open FrontierWords FrontierDetectors
namespace FrontierCertifiedMixed

def mixedAt (i:Fin 146) (j:Fin 318) : ℚ :=
  FrontierMixedTable.mixed (row i).1 (row i).2 (indexedWord j)

def physicalAt (i:Fin 146) (j:Fin 318) : ℝ :=
  ∑ d ∈ Finset.range (WPB.wordDeg (FrontierWords.word (indexedWord j))+1),
    labelIntegral (readMark (row i).1) (X^(row i).2) theta d
      (((FrontierWords.word (indexedWord j)).kern.dilate (FrontierWords.psi:ℝ)).f d)

theorem row_facts (i:Fin 146):validMark (row i).1=true ∧ 0<(row i).2 := by
  have K : ∀ n:Fin 146,validMark (row n).1=true ∧ 0<(row n).2 := by decide +kernel
  exact K i

theorem actual_physicalAt (rh:RiemannHypothesis) (wt:BHB.Weight) (i:Fin 146) (j:Fin 318) :
    MomentLimit wt.toHeightWeight (fun T z=>(FrontierDetectors.detector i T z*
      star ((FrontierWords.word (indexedWord j)).eval (FrontierWords.psi:ℝ) T z)).re) (physicalAt i j) := by
  obtain ⟨hi,pi⟩:=row_facts i
  obtain ⟨_,li⟩:=read_valid _ hi
  have H:=actual_mixed rh wt _ li ((row i).2-1) (indexedWord_mem j)
  simpa only [FrontierDetectors.detector,theta,physicalAt,Nat.sub_add_cancel pi] using H

#print axioms actual_physicalAt
end FrontierCertifiedMixed
end
