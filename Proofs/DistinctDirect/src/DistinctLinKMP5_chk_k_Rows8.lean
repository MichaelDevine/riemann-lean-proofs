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
private theorem chk_k_row480 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 480 5 = true := by decide +kernel

private theorem chk_k_row485 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 485 5 = true := by decide +kernel

private theorem chk_k_row490 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 490 5 = true := by decide +kernel

private theorem chk_k_row495 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 495 5 = true := by decide +kernel

private theorem chk_k_row500 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 500 5 = true := by decide +kernel

private theorem chk_k_row505 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 505 5 = true := by decide +kernel

private theorem chk_k_row510 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 510 5 = true := by decide +kernel

private theorem chk_k_row515 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 515 5 = true := by decide +kernel

private theorem chk_k_row520 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 520 5 = true := by decide +kernel

private theorem chk_k_row525 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 525 5 = true := by decide +kernel

private theorem chk_k_row530 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 530 5 = true := by decide +kernel

private theorem chk_k_row535 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 535 5 = true := by decide +kernel

theorem chk_k_group8 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 480 60 = true :=
  (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 480 30 30 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 480 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 480 5 10 chk_k_row480 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 485 5 5 chk_k_row485 chk_k_row490)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 495 5 10 chk_k_row495 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 500 5 5 chk_k_row500 chk_k_row505))) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 510 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 510 5 10 chk_k_row510 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 515 5 5 chk_k_row515 chk_k_row520)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 525 5 10 chk_k_row525 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 530 5 5 chk_k_row530 chk_k_row535))))

end
end DistinctLinKMP5
