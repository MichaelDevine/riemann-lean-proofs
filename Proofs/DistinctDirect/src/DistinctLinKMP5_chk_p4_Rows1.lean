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
private theorem chk_p4_row60 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 60 5 = true := by decide +kernel

private theorem chk_p4_row65 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 65 5 = true := by decide +kernel

private theorem chk_p4_row70 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 70 5 = true := by decide +kernel

private theorem chk_p4_row75 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 75 5 = true := by decide +kernel

private theorem chk_p4_row80 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 80 5 = true := by decide +kernel

private theorem chk_p4_row85 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 85 5 = true := by decide +kernel

private theorem chk_p4_row90 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 90 5 = true := by decide +kernel

private theorem chk_p4_row95 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 95 5 = true := by decide +kernel

private theorem chk_p4_row100 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 100 5 = true := by decide +kernel

private theorem chk_p4_row105 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 105 5 = true := by decide +kernel

private theorem chk_p4_row110 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 110 5 = true := by decide +kernel

private theorem chk_p4_row115 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 115 5 = true := by decide +kernel

theorem chk_p4_group1 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 60 60 = true :=
  (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 60 30 30 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 60 15 15 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 60 5 10 chk_p4_row60 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 65 5 5 chk_p4_row65 chk_p4_row70)) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 75 5 10 chk_p4_row75 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 80 5 5 chk_p4_row80 chk_p4_row85))) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 90 15 15 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 90 5 10 chk_p4_row90 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 95 5 5 chk_p4_row95 chk_p4_row100)) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 105 5 10 chk_p4_row105 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 110 5 5 chk_p4_row110 chk_p4_row115))))

end
end DistinctLinKMP5
