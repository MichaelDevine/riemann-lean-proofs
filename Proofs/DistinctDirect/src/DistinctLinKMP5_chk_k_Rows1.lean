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
private theorem chk_k_row60 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 60 5 = true := by decide +kernel

private theorem chk_k_row65 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 65 5 = true := by decide +kernel

private theorem chk_k_row70 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 70 5 = true := by decide +kernel

private theorem chk_k_row75 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 75 5 = true := by decide +kernel

private theorem chk_k_row80 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 80 5 = true := by decide +kernel

private theorem chk_k_row85 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 85 5 = true := by decide +kernel

private theorem chk_k_row90 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 90 5 = true := by decide +kernel

private theorem chk_k_row95 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 95 5 = true := by decide +kernel

private theorem chk_k_row100 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 100 5 = true := by decide +kernel

private theorem chk_k_row105 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 105 5 = true := by decide +kernel

private theorem chk_k_row110 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 110 5 = true := by decide +kernel

private theorem chk_k_row115 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 115 5 = true := by decide +kernel

theorem chk_k_group1 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 60 60 = true :=
  (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 60 30 30 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 60 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 60 5 10 chk_k_row60 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 65 5 5 chk_k_row65 chk_k_row70)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 75 5 10 chk_k_row75 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 80 5 5 chk_k_row80 chk_k_row85))) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 90 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 90 5 10 chk_k_row90 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 95 5 5 chk_k_row95 chk_k_row100)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 105 5 10 chk_k_row105 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 110 5 5 chk_k_row110 chk_k_row115))))

end
end DistinctLinKMP5
