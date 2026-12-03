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
private theorem chk_k_row0 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 0 5 = true := by decide +kernel

private theorem chk_k_row5 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 5 5 = true := by decide +kernel

private theorem chk_k_row10 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 10 5 = true := by decide +kernel

private theorem chk_k_row15 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 15 5 = true := by decide +kernel

private theorem chk_k_row20 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 20 5 = true := by decide +kernel

private theorem chk_k_row25 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 25 5 = true := by decide +kernel

private theorem chk_k_row30 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 30 5 = true := by decide +kernel

private theorem chk_k_row35 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 35 5 = true := by decide +kernel

private theorem chk_k_row40 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 40 5 = true := by decide +kernel

private theorem chk_k_row45 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 45 5 = true := by decide +kernel

private theorem chk_k_row50 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 50 5 = true := by decide +kernel

private theorem chk_k_row55 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 55 5 = true := by decide +kernel

theorem chk_k_group0 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 0 60 = true :=
  (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 0 30 30 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 0 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 0 5 10 chk_k_row0 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 5 5 5 chk_k_row5 chk_k_row10)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 15 5 10 chk_k_row15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 20 5 5 chk_k_row20 chk_k_row25))) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 30 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 30 5 10 chk_k_row30 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 35 5 5 chk_k_row35 chk_k_row40)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 45 5 10 chk_k_row45 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 50 5 5 chk_k_row50 chk_k_row55))))

end
end DistinctLinKMP5
