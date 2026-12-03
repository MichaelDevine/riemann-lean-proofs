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
private theorem chk_k_row300 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 300 5 = true := by decide +kernel

private theorem chk_k_row305 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 305 5 = true := by decide +kernel

private theorem chk_k_row310 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 310 5 = true := by decide +kernel

private theorem chk_k_row315 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 315 5 = true := by decide +kernel

private theorem chk_k_row320 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 320 5 = true := by decide +kernel

private theorem chk_k_row325 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 325 5 = true := by decide +kernel

private theorem chk_k_row330 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 330 5 = true := by decide +kernel

private theorem chk_k_row335 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 335 5 = true := by decide +kernel

private theorem chk_k_row340 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 340 5 = true := by decide +kernel

private theorem chk_k_row345 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 345 5 = true := by decide +kernel

private theorem chk_k_row350 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 350 5 = true := by decide +kernel

private theorem chk_k_row355 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 355 5 = true := by decide +kernel

theorem chk_k_group5 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 300 60 = true :=
  (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 300 30 30 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 300 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 300 5 10 chk_k_row300 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 305 5 5 chk_k_row305 chk_k_row310)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 315 5 10 chk_k_row315 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 320 5 5 chk_k_row320 chk_k_row325))) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 330 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 330 5 10 chk_k_row330 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 335 5 5 chk_k_row335 chk_k_row340)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 345 5 10 chk_k_row345 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 350 5 5 chk_k_row350 chk_k_row355))))

end
end DistinctLinKMP5
