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
private theorem chk_m1_row0 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 0 5 = true := by decide +kernel

private theorem chk_m1_row5 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 5 5 = true := by decide +kernel

private theorem chk_m1_row10 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 10 5 = true := by decide +kernel

private theorem chk_m1_row15 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 15 5 = true := by decide +kernel

private theorem chk_m1_row20 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 20 5 = true := by decide +kernel

private theorem chk_m1_row25 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 25 5 = true := by decide +kernel

private theorem chk_m1_row30 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 30 5 = true := by decide +kernel

private theorem chk_m1_row35 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 35 5 = true := by decide +kernel

private theorem chk_m1_row40 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 40 5 = true := by decide +kernel

private theorem chk_m1_row45 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 45 5 = true := by decide +kernel

private theorem chk_m1_row50 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 50 5 = true := by decide +kernel

private theorem chk_m1_row55 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 55 5 = true := by decide +kernel

theorem chk_m1_group0 : affBatch false c_denDist5 tabM1Dist tabKDist tabY1Dist 0 60 = true :=
  (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 0 30 30 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 0 15 15 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 0 5 10 chk_m1_row0 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 5 5 5 chk_m1_row5 chk_m1_row10)) (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 15 5 10 chk_m1_row15 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 20 5 5 chk_m1_row20 chk_m1_row25))) (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 30 15 15 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 30 5 10 chk_m1_row30 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 35 5 5 chk_m1_row35 chk_m1_row40)) (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 45 5 10 chk_m1_row45 (affBatchJoin false c_denDist5 tabM1Dist tabKDist tabY1Dist 50 5 5 chk_m1_row50 chk_m1_row55))))

end
end DistinctLinKMP5
