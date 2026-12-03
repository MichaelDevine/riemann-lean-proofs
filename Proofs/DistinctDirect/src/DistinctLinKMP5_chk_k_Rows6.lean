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
private theorem chk_k_row360 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 360 5 = true := by decide +kernel

private theorem chk_k_row365 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 365 5 = true := by decide +kernel

private theorem chk_k_row370 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 370 5 = true := by decide +kernel

private theorem chk_k_row375 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 375 5 = true := by decide +kernel

private theorem chk_k_row380 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 380 5 = true := by decide +kernel

private theorem chk_k_row385 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 385 5 = true := by decide +kernel

private theorem chk_k_row390 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 390 5 = true := by decide +kernel

private theorem chk_k_row395 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 395 5 = true := by decide +kernel

private theorem chk_k_row400 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 400 5 = true := by decide +kernel

private theorem chk_k_row405 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 405 5 = true := by decide +kernel

private theorem chk_k_row410 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 410 5 = true := by decide +kernel

private theorem chk_k_row415 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 415 5 = true := by decide +kernel

theorem chk_k_group6 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 360 60 = true :=
  (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 360 30 30 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 360 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 360 5 10 chk_k_row360 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 365 5 5 chk_k_row365 chk_k_row370)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 375 5 10 chk_k_row375 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 380 5 5 chk_k_row380 chk_k_row385))) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 390 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 390 5 10 chk_k_row390 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 395 5 5 chk_k_row395 chk_k_row400)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 405 5 10 chk_k_row405 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 410 5 5 chk_k_row410 chk_k_row415))))

end
end DistinctLinKMP5
