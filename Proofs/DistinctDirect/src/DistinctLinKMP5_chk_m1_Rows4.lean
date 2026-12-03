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
private theorem chk_m1_row240 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 240 5 = true := by decide +kernel

private theorem chk_m1_row245 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 245 5 = true := by decide +kernel

private theorem chk_m1_row250 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 250 5 = true := by decide +kernel

private theorem chk_m1_row255 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 255 5 = true := by decide +kernel

private theorem chk_m1_row260 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 260 5 = true := by decide +kernel

private theorem chk_m1_row265 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 265 5 = true := by decide +kernel

private theorem chk_m1_row270 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 270 5 = true := by decide +kernel

private theorem chk_m1_row275 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 275 5 = true := by decide +kernel

private theorem chk_m1_row280 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 280 5 = true := by decide +kernel

private theorem chk_m1_row285 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 285 5 = true := by decide +kernel

private theorem chk_m1_row290 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 290 5 = true := by decide +kernel

private theorem chk_m1_row295 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 295 5 = true := by decide +kernel

theorem chk_m1_group4 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 240 60 = true :=
  (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 240 30 30 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 240 15 15 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 240 5 10 chk_m1_row240 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 245 5 5 chk_m1_row245 chk_m1_row250)) (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 255 5 10 chk_m1_row255 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 260 5 5 chk_m1_row260 chk_m1_row265))) (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 270 15 15 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 270 5 10 chk_m1_row270 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 275 5 5 chk_m1_row275 chk_m1_row280)) (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 285 5 10 chk_m1_row285 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 290 5 5 chk_m1_row290 chk_m1_row295))))

end
end DistinctLinKMP5
