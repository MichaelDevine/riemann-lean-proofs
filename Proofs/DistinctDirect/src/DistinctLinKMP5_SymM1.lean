/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` row-wise verification of `tabKDist`, `tabM1Dist`, `tabP3Dist`, `tabP4Dist`, `tabP5Dist`,
   and symmetry of `tabKDist` and `tabM1Dist`. Apache-2.0. -/
import DistinctTrialYZ5
import DistinctTrialKMP5
import FrontierDistinctAssembly5
import Frontier580ProductHelper
namespace DistinctLinKMP5
open Frontier580Finite5 FrontierDistinctAssembly5 DistinctTrial5 Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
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


private theorem m1Rect : tabM1Dist.toList.all (fun r => Nat.beq r.toList.length 580) = true := by decide +kernel
private theorem m1SymFast : eqMatIntH (mapToList tabM1Dist.toList) (fastTrans 580 (mapToList tabM1Dist.toList)) = true := by decide +kernel

theorem tabM1Dist_sym : (read tabM1Dist : Matrix W4 W4 ℤ).transpose = read tabM1Dist := by
  have hr : ∀ r ∈ tabM1Dist.toList, r.size = 580 := fun r hr => by simpa using List.all_eq_true.mp m1Rect r hr
  have htr : eqMatIntH (tabM1Dist.toList.map Array.toList) (transposeLH 580 (tabM1Dist.toList.map Array.toList)) = true := by
    simpa only [mapToList_eq, fastTrans_eq] using m1SymFast
  exact (read_transpose_of_listsH tabM1Dist tabM1Dist 580 580 hr (eqMatIntH_eq htr)).symm


end
end DistinctLinKMP5
