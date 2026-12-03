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
private theorem chk_m1_row540 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 540 5 = true := by decide +kernel

private theorem chk_m1_row545 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 545 5 = true := by decide +kernel

private theorem chk_m1_row550 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 550 5 = true := by decide +kernel

private theorem chk_m1_row555 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 555 5 = true := by decide +kernel

private theorem chk_m1_row560 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 560 5 = true := by decide +kernel

private theorem chk_m1_row565 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 565 5 = true := by decide +kernel

private theorem chk_m1_row570 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 570 5 = true := by decide +kernel

private theorem chk_m1_row575 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 575 5 = true := by decide +kernel

theorem chk_m1_group9 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 540 40 = true :=
  (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 540 20 20 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 540 10 10 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 540 5 5 chk_m1_row540 chk_m1_row545) (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 550 5 5 chk_m1_row550 chk_m1_row555)) (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 560 10 10 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 560 5 5 chk_m1_row560 chk_m1_row565) (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 570 5 5 chk_m1_row570 chk_m1_row575)))

end
end DistinctLinKMP5
