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
private theorem chk_p5_row60 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 60 5 = true := by decide +kernel

private theorem chk_p5_row65 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 65 5 = true := by decide +kernel

private theorem chk_p5_row70 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 70 5 = true := by decide +kernel

private theorem chk_p5_row75 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 75 5 = true := by decide +kernel

private theorem chk_p5_row80 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 80 5 = true := by decide +kernel

private theorem chk_p5_row85 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 85 5 = true := by decide +kernel

private theorem chk_p5_row90 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 90 5 = true := by decide +kernel

private theorem chk_p5_row95 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 95 5 = true := by decide +kernel

private theorem chk_p5_row100 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 100 5 = true := by decide +kernel

private theorem chk_p5_row105 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 105 5 = true := by decide +kernel

private theorem chk_p5_row110 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 110 5 = true := by decide +kernel

private theorem chk_p5_row115 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 115 5 = true := by decide +kernel

theorem chk_p5_group1 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 60 60 = true :=
  (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 60 30 30 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 60 15 15 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 60 5 10 chk_p5_row60 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 65 5 5 chk_p5_row65 chk_p5_row70)) (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 75 5 10 chk_p5_row75 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 80 5 5 chk_p5_row80 chk_p5_row85))) (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 90 15 15 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 90 5 10 chk_p5_row90 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 95 5 5 chk_p5_row95 chk_p5_row100)) (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 105 5 10 chk_p5_row105 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 110 5 5 chk_p5_row110 chk_p5_row115))))

end
end DistinctLinKMP5
