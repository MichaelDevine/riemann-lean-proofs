/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` row-wise verification of `tabKDist`, `tabM1Dist`, `tabP3Dist`, `tabP4Dist`, `tabP5Dist`,
   and symmetry of `tabKDist` and `tabM1Dist`. Apache-2.0. -/
import DistinctLinKMP5_AffineCore
namespace DistinctLinKMP5
open Frontier580Finite5 FrontierDistinctAssembly5 DistinctTrial5 Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem chk_k_row180 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 180 5 = true := by decide +kernel

private theorem chk_k_row185 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 185 5 = true := by decide +kernel

private theorem chk_k_row190 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 190 5 = true := by decide +kernel

private theorem chk_k_row195 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 195 5 = true := by decide +kernel

private theorem chk_k_row200 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 200 5 = true := by decide +kernel

private theorem chk_k_row205 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 205 5 = true := by decide +kernel

private theorem chk_k_row210 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 210 5 = true := by decide +kernel

private theorem chk_k_row215 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 215 5 = true := by decide +kernel

private theorem chk_k_row220 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 220 5 = true := by decide +kernel

private theorem chk_k_row225 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 225 5 = true := by decide +kernel

private theorem chk_k_row230 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 230 5 = true := by decide +kernel

private theorem chk_k_row235 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 235 5 = true := by decide +kernel

theorem chk_k_group3 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 180 60 = true :=
  (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 180 30 30 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 180 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 180 5 10 chk_k_row180 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 185 5 5 chk_k_row185 chk_k_row190)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 195 5 10 chk_k_row195 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 200 5 5 chk_k_row200 chk_k_row205))) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 210 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 210 5 10 chk_k_row210 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 215 5 5 chk_k_row215 chk_k_row220)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 225 5 10 chk_k_row225 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 230 5 5 chk_k_row230 chk_k_row235))))

end
end DistinctLinKMP5
