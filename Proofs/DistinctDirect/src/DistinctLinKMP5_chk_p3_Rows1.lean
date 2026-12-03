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
private theorem chk_p3_row60 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 60 5 = true := by decide +kernel

private theorem chk_p3_row65 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 65 5 = true := by decide +kernel

private theorem chk_p3_row70 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 70 5 = true := by decide +kernel

private theorem chk_p3_row75 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 75 5 = true := by decide +kernel

private theorem chk_p3_row80 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 80 5 = true := by decide +kernel

private theorem chk_p3_row85 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 85 5 = true := by decide +kernel

private theorem chk_p3_row90 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 90 5 = true := by decide +kernel

private theorem chk_p3_row95 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 95 5 = true := by decide +kernel

private theorem chk_p3_row100 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 100 5 = true := by decide +kernel

private theorem chk_p3_row105 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 105 5 = true := by decide +kernel

private theorem chk_p3_row110 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 110 5 = true := by decide +kernel

private theorem chk_p3_row115 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 115 5 = true := by decide +kernel

theorem chk_p3_group1 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 60 60 = true :=
  (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 60 30 30 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 60 15 15 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 60 5 10 chk_p3_row60 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 65 5 5 chk_p3_row65 chk_p3_row70)) (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 75 5 10 chk_p3_row75 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 80 5 5 chk_p3_row80 chk_p3_row85))) (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 90 15 15 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 90 5 10 chk_p3_row90 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 95 5 5 chk_p3_row95 chk_p3_row100)) (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 105 5 10 chk_p3_row105 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 110 5 5 chk_p3_row110 chk_p3_row115))))

end
end DistinctLinKMP5
