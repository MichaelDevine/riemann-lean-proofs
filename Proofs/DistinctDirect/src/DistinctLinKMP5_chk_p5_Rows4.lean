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
private theorem chk_p5_row240 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 240 5 = true := by decide +kernel

private theorem chk_p5_row245 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 245 5 = true := by decide +kernel

private theorem chk_p5_row250 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 250 5 = true := by decide +kernel

private theorem chk_p5_row255 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 255 5 = true := by decide +kernel

private theorem chk_p5_row260 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 260 5 = true := by decide +kernel

private theorem chk_p5_row265 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 265 5 = true := by decide +kernel

private theorem chk_p5_row270 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 270 5 = true := by decide +kernel

private theorem chk_p5_row275 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 275 5 = true := by decide +kernel

private theorem chk_p5_row280 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 280 5 = true := by decide +kernel

private theorem chk_p5_row285 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 285 5 = true := by decide +kernel

private theorem chk_p5_row290 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 290 5 = true := by decide +kernel

private theorem chk_p5_row295 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 295 5 = true := by decide +kernel

theorem chk_p5_group4 : affBatch false 0 tabP5Dist tabKDist tabZ5Dist 240 60 = true :=
  (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 240 30 30 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 240 15 15 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 240 5 10 chk_p5_row240 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 245 5 5 chk_p5_row245 chk_p5_row250)) (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 255 5 10 chk_p5_row255 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 260 5 5 chk_p5_row260 chk_p5_row265))) (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 270 15 15 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 270 5 10 chk_p5_row270 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 275 5 5 chk_p5_row275 chk_p5_row280)) (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 285 5 10 chk_p5_row285 (affBatchJoin false 0 tabP5Dist tabKDist tabZ5Dist 290 5 5 chk_p5_row290 chk_p5_row295))))

end
end DistinctLinKMP5
