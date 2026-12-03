/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import DistinctCholData_M1
import DistinctTrialKMP5
import FrontierDistinctAssembly5
import Frontier580RowSplit
namespace DistinctPos_M1_Checks
open Frontier580ProductHelper FrontierDistinctAssembly5 DistinctTrial5 DistinctCholData_M1
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512
private def zipCons : List ℤ → List (List ℤ) → List (List ℤ)
  | x :: xs, y :: ys => (x :: y) :: zipCons xs ys
  | _, _ => []

private theorem zipCons_eq : ∀ (xs : List ℤ) (yss : List (List ℤ)),
    zipCons xs yss = List.zipWith List.cons xs yss
  | [], _ => by simp [zipCons]
  | _ :: _, [] => by simp [zipCons]
  | x :: xs, y :: ys => by simp [zipCons, zipCons_eq xs ys]

private def repNil : ℕ → List (List ℤ)
  | 0 => []
  | k + 1 => [] :: repNil k

private theorem repNil_eq : ∀ n : ℕ, repNil n = List.replicate n []
  | 0 => rfl
  | k + 1 => by simp [repNil, List.replicate_succ, repNil_eq k]

private def fastTrans (n : ℕ) : List (List ℤ) → List (List ℤ)
  | [] => repNil n
  | r :: rs => zipCons r (fastTrans n rs)

private theorem fastTrans_eq (n : ℕ) : ∀ rs : List (List ℤ),
    fastTrans n rs = transposeLH n rs
  | [] => by simp [fastTrans, transposeLH, repNil_eq]
  | r :: rs => by simp [fastTrans, transposeLH, zipCons_eq, fastTrans_eq n rs]

private def mapToList : List (Array ℤ) → List (List ℤ)
  | [] => []
  | r :: rs => r.toList :: mapToList rs

private theorem mapToList_eq : ∀ rs : List (Array ℤ),
    mapToList rs = rs.map Array.toList
  | [] => rfl
  | r :: rs => by simp [mapToList, mapToList_eq rs]


theorem lRect : tabL_M1.toList.all (fun r => Nat.beq r.toList.length 580) = true := by decide +kernel
theorem aRect : tabM1Dist.toList.all (fun r => Nat.beq r.toList.length 580) = true := by decide +kernel
private theorem lTransFast :
    eqMatIntH (mapToList tabLT_M1.toList) (fastTrans 580 (mapToList tabL_M1.toList)) = true := by decide +kernel
private theorem aSymFast :
    eqMatIntH (mapToList tabM1Dist.toList) (fastTrans 580 (mapToList tabM1Dist.toList)) = true := by decide +kernel

theorem lTransB :
    eqMatIntH (tabLT_M1.toList.map Array.toList) (transposeLH 580 (tabL_M1.toList.map Array.toList)) = true := by
  simpa only [mapToList_eq, fastTrans_eq] using lTransFast

theorem aSymB :
    eqMatIntH (tabM1Dist.toList.map Array.toList) (transposeLH 580 (tabM1Dist.toList.map Array.toList)) = true := by
  simpa only [mapToList_eq, fastTrans_eq] using aSymFast
end
end DistinctPos_M1_Checks
