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
private theorem chk_k_row240 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 240 5 = true := by decide +kernel

private theorem chk_k_row245 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 245 5 = true := by decide +kernel

private theorem chk_k_row250 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 250 5 = true := by decide +kernel

private theorem chk_k_row255 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 255 5 = true := by decide +kernel

private theorem chk_k_row260 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 260 5 = true := by decide +kernel

private theorem chk_k_row265 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 265 5 = true := by decide +kernel

private theorem chk_k_row270 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 270 5 = true := by decide +kernel

private theorem chk_k_row275 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 275 5 = true := by decide +kernel

private theorem chk_k_row280 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 280 5 = true := by decide +kernel

private theorem chk_k_row285 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 285 5 = true := by decide +kernel

private theorem chk_k_row290 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 290 5 = true := by decide +kernel

private theorem chk_k_row295 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 295 5 = true := by decide +kernel

theorem chk_k_group4 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 240 60 = true :=
  (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 240 30 30 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 240 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 240 5 10 chk_k_row240 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 245 5 5 chk_k_row245 chk_k_row250)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 255 5 10 chk_k_row255 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 260 5 5 chk_k_row260 chk_k_row265))) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 270 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 270 5 10 chk_k_row270 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 275 5 5 chk_k_row275 chk_k_row280)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 285 5 10 chk_k_row285 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 290 5 5 chk_k_row290 chk_k_row295))))

end
end DistinctLinKMP5
