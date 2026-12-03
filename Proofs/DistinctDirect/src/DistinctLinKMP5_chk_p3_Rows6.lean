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
private theorem chk_p3_row360 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 360 5 = true := by decide +kernel

private theorem chk_p3_row365 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 365 5 = true := by decide +kernel

private theorem chk_p3_row370 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 370 5 = true := by decide +kernel

private theorem chk_p3_row375 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 375 5 = true := by decide +kernel

private theorem chk_p3_row380 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 380 5 = true := by decide +kernel

private theorem chk_p3_row385 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 385 5 = true := by decide +kernel

private theorem chk_p3_row390 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 390 5 = true := by decide +kernel

private theorem chk_p3_row395 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 395 5 = true := by decide +kernel

private theorem chk_p3_row400 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 400 5 = true := by decide +kernel

private theorem chk_p3_row405 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 405 5 = true := by decide +kernel

private theorem chk_p3_row410 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 410 5 = true := by decide +kernel

private theorem chk_p3_row415 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 415 5 = true := by decide +kernel

theorem chk_p3_group6 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 360 60 = true :=
  (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 360 30 30 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 360 15 15 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 360 5 10 chk_p3_row360 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 365 5 5 chk_p3_row365 chk_p3_row370)) (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 375 5 10 chk_p3_row375 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 380 5 5 chk_p3_row380 chk_p3_row385))) (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 390 15 15 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 390 5 10 chk_p3_row390 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 395 5 5 chk_p3_row395 chk_p3_row400)) (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 405 5 10 chk_p3_row405 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 410 5 5 chk_p3_row410 chk_p3_row415))))

end
end DistinctLinKMP5
