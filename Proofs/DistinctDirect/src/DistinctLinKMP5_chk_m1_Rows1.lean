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
private theorem chk_m1_row60 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 60 5 = true := by decide +kernel

private theorem chk_m1_row65 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 65 5 = true := by decide +kernel

private theorem chk_m1_row70 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 70 5 = true := by decide +kernel

private theorem chk_m1_row75 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 75 5 = true := by decide +kernel

private theorem chk_m1_row80 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 80 5 = true := by decide +kernel

private theorem chk_m1_row85 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 85 5 = true := by decide +kernel

private theorem chk_m1_row90 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 90 5 = true := by decide +kernel

private theorem chk_m1_row95 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 95 5 = true := by decide +kernel

private theorem chk_m1_row100 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 100 5 = true := by decide +kernel

private theorem chk_m1_row105 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 105 5 = true := by decide +kernel

private theorem chk_m1_row110 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 110 5 = true := by decide +kernel

private theorem chk_m1_row115 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 115 5 = true := by decide +kernel

theorem chk_m1_group1 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 60 60 = true :=
  (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 60 30 30 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 60 15 15 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 60 5 10 chk_m1_row60 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 65 5 5 chk_m1_row65 chk_m1_row70)) (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 75 5 10 chk_m1_row75 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 80 5 5 chk_m1_row80 chk_m1_row85))) (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 90 15 15 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 90 5 10 chk_m1_row90 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 95 5 5 chk_m1_row95 chk_m1_row100)) (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 105 5 10 chk_m1_row105 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 110 5 5 chk_m1_row110 chk_m1_row115))))

end
end DistinctLinKMP5
