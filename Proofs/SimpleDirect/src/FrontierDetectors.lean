/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The selected 146 marked derivative detectors in the exact certificate's order. -/
import GramBoardAgreement
import FrontierScalar
noncomputable section
open Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed FortyBoxPhysicalWords
open FortyBoxGram.Physical
namespace FrontierDetectors

def rows : Array (List ℕ × ℕ) := #[
  ([],1),
  ([],2),
  ([],3),
  ([],4),
  ([],5),
  ([],6),
  ([],7),
  ([],8),
  ([],9),
  ([],10),
  ([],11),
  ([],12),
  ([],13),
  ([],14),
  ([],15),
  ([],16),
  ([1],1),
  ([1],2),
  ([1],3),
  ([1],4),
  ([1],5),
  ([1],6),
  ([2],1),
  ([2],2),
  ([2],3),
  ([2],4),
  ([2],5),
  ([2],6),
  ([3],1),
  ([3],2),
  ([3],3),
  ([3],4),
  ([3],5),
  ([3],6),
  ([4],1),
  ([4],2),
  ([4],3),
  ([4],4),
  ([4],5),
  ([4],6),
  ([5],1),
  ([5],2),
  ([5],3),
  ([5],4),
  ([5],5),
  ([5],6),
  ([1, 1],1),
  ([1, 1],2),
  ([1, 1],3),
  ([1, 1],4),
  ([1, 2],1),
  ([1, 2],2),
  ([1, 2],3),
  ([1, 2],4),
  ([2, 2],1),
  ([2, 2],2),
  ([2, 2],3),
  ([2, 2],4),
  ([1, 3],1),
  ([1, 3],2),
  ([1, 3],3),
  ([1, 3],4),
  ([1],7),
  ([1],8),
  ([1],9),
  ([2],7),
  ([2],8),
  ([2],9),
  ([3],7),
  ([3],8),
  ([3],9),
  ([4],7),
  ([4],8),
  ([4],9),
  ([5],7),
  ([5],8),
  ([5],9),
  ([6],1),
  ([6],2),
  ([6],3),
  ([6],4),
  ([6],5),
  ([7],1),
  ([7],2),
  ([7],3),
  ([7],4),
  ([7],5),
  ([8],1),
  ([8],2),
  ([8],3),
  ([8],4),
  ([8],5),
  ([9],1),
  ([9],2),
  ([9],3),
  ([9],4),
  ([9],5),
  ([10],1),
  ([10],2),
  ([10],3),
  ([10],4),
  ([10],5),
  ([1, 1],5),
  ([1, 1],6),
  ([1, 1],7),
  ([1, 2],5),
  ([1, 2],6),
  ([1, 2],7),
  ([2, 2],5),
  ([2, 2],6),
  ([2, 2],7),
  ([1, 3],5),
  ([1, 3],6),
  ([1, 3],7),
  ([1, 4],1),
  ([1, 4],2),
  ([1, 4],3),
  ([1, 4],4),
  ([2, 3],1),
  ([2, 3],2),
  ([2, 3],3),
  ([2, 3],4),
  ([1, 5],1),
  ([1, 5],2),
  ([1, 5],3),
  ([1, 5],4),
  ([2, 4],1),
  ([2, 4],2),
  ([2, 4],3),
  ([2, 4],4),
  ([3, 3],1),
  ([3, 3],2),
  ([3, 3],3),
  ([3, 3],4),
  ([1, 6],1),
  ([1, 6],2),
  ([1, 6],3),
  ([1, 6],4),
  ([2, 5],1),
  ([2, 5],2),
  ([2, 5],3),
  ([2, 5],4),
  ([3, 4],1),
  ([3, 4],2),
  ([3, 4],3),
  ([3, 4],4)]

def row (i : Fin 146) := rows[i.val]'(by change i.val<146; exact i.isLt)
def theta : ℚ := FrontierWords.psi/2
def gramAt (i j : Fin 146) : ℚ :=
  FortyBoxGram.gram (row i).1 (row i).2 (row j).1 (row j).2 theta
def detector (i : Fin 146) (T : ℝ) (z : ℂ) : ℂ :=
  physicalDetector (readMark (row i).1) (X^(row i).2) theta T z

private theorem validity : ∀ i : Fin 146, validMark (row i).1=true ∧ 0<(row i).2 := by
  decide +kernel

theorem actual_gram (rh : RiemannHypothesis) (wt : BHB.Weight) (i j : Fin 146) :
    MomentLimit wt.toHeightWeight (fun T z => (detector i T z * star (detector j T z)).re)
      (gramAt i j:ℝ) := by
  obtain ⟨hi,pi⟩ := validity i
  obtain ⟨hj,pj⟩ := validity j
  obtain ⟨ei,li⟩ := read_valid _ hi
  obtain ⟨ej,lj⟩ := read_valid _ hj
  have pr := physical_native_gram rh _ _ li lj ((row i).2-1) ((row j).2-1) wt
    (θ:=theta) (by norm_num [theta,FrontierWords.psi]) (by norm_num [theta,FrontierWords.psi])
  simpa only [ei,ej,Nat.sub_add_cancel pi,Nat.sub_add_cancel pj,gramAt,detector] using pr

#print axioms actual_gram
end FrontierDetectors
end
