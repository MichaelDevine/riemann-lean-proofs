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
private theorem chk_p4_row360 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 360 5 = true := by decide +kernel

private theorem chk_p4_row365 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 365 5 = true := by decide +kernel

private theorem chk_p4_row370 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 370 5 = true := by decide +kernel

private theorem chk_p4_row375 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 375 5 = true := by decide +kernel

private theorem chk_p4_row380 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 380 5 = true := by decide +kernel

private theorem chk_p4_row385 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 385 5 = true := by decide +kernel

private theorem chk_p4_row390 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 390 5 = true := by decide +kernel

private theorem chk_p4_row395 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 395 5 = true := by decide +kernel

private theorem chk_p4_row400 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 400 5 = true := by decide +kernel

private theorem chk_p4_row405 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 405 5 = true := by decide +kernel

private theorem chk_p4_row410 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 410 5 = true := by decide +kernel

private theorem chk_p4_row415 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 415 5 = true := by decide +kernel

theorem chk_p4_group6 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 360 60 = true :=
  (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 360 30 30 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 360 15 15 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 360 5 10 chk_p4_row360 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 365 5 5 chk_p4_row365 chk_p4_row370)) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 375 5 10 chk_p4_row375 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 380 5 5 chk_p4_row380 chk_p4_row385))) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 390 15 15 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 390 5 10 chk_p4_row390 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 395 5 5 chk_p4_row395 chk_p4_row400)) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 405 5 10 chk_p4_row405 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 410 5 5 chk_p4_row410 chk_p4_row415))))

end
end DistinctLinKMP5
