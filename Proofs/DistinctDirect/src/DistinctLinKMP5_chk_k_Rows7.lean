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
private theorem chk_k_row420 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 420 5 = true := by decide +kernel

private theorem chk_k_row425 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 425 5 = true := by decide +kernel

private theorem chk_k_row430 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 430 5 = true := by decide +kernel

private theorem chk_k_row435 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 435 5 = true := by decide +kernel

private theorem chk_k_row440 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 440 5 = true := by decide +kernel

private theorem chk_k_row445 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 445 5 = true := by decide +kernel

private theorem chk_k_row450 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 450 5 = true := by decide +kernel

private theorem chk_k_row455 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 455 5 = true := by decide +kernel

private theorem chk_k_row460 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 460 5 = true := by decide +kernel

private theorem chk_k_row465 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 465 5 = true := by decide +kernel

private theorem chk_k_row470 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 470 5 = true := by decide +kernel

private theorem chk_k_row475 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 475 5 = true := by decide +kernel

theorem chk_k_group7 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 420 60 = true :=
  (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 420 30 30 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 420 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 420 5 10 chk_k_row420 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 425 5 5 chk_k_row425 chk_k_row430)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 435 5 10 chk_k_row435 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 440 5 5 chk_k_row440 chk_k_row445))) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 450 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 450 5 10 chk_k_row450 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 455 5 5 chk_k_row455 chk_k_row460)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 465 5 10 chk_k_row465 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 470 5 5 chk_k_row470 chk_k_row475))))

end
end DistinctLinKMP5
