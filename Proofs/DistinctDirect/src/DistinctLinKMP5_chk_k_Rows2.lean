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
private theorem chk_k_row120 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 120 5 = true := by decide +kernel

private theorem chk_k_row125 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 125 5 = true := by decide +kernel

private theorem chk_k_row130 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 130 5 = true := by decide +kernel

private theorem chk_k_row135 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 135 5 = true := by decide +kernel

private theorem chk_k_row140 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 140 5 = true := by decide +kernel

private theorem chk_k_row145 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 145 5 = true := by decide +kernel

private theorem chk_k_row150 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 150 5 = true := by decide +kernel

private theorem chk_k_row155 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 155 5 = true := by decide +kernel

private theorem chk_k_row160 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 160 5 = true := by decide +kernel

private theorem chk_k_row165 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 165 5 = true := by decide +kernel

private theorem chk_k_row170 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 170 5 = true := by decide +kernel

private theorem chk_k_row175 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 175 5 = true := by decide +kernel

theorem chk_k_group2 : affBatch true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 120 60 = true :=
  (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 120 30 30 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 120 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 120 5 10 chk_k_row120 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 125 5 5 chk_k_row125 chk_k_row130)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 135 5 10 chk_k_row135 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 140 5 5 chk_k_row140 chk_k_row145))) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 150 15 15 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 150 5 10 chk_k_row150 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 155 5 5 chk_k_row155 chk_k_row160)) (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 165 5 10 chk_k_row165 (affBatchJoin true c_neg_den5 tabKDist tabZ2Dist tabP2Dist 170 5 5 chk_k_row170 chk_k_row175))))

end
end DistinctLinKMP5
