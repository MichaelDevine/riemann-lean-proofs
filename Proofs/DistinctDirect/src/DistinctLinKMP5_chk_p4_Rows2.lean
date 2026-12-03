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
private theorem chk_p4_row120 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 120 5 = true := by decide +kernel

private theorem chk_p4_row125 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 125 5 = true := by decide +kernel

private theorem chk_p4_row130 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 130 5 = true := by decide +kernel

private theorem chk_p4_row135 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 135 5 = true := by decide +kernel

private theorem chk_p4_row140 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 140 5 = true := by decide +kernel

private theorem chk_p4_row145 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 145 5 = true := by decide +kernel

private theorem chk_p4_row150 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 150 5 = true := by decide +kernel

private theorem chk_p4_row155 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 155 5 = true := by decide +kernel

private theorem chk_p4_row160 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 160 5 = true := by decide +kernel

private theorem chk_p4_row165 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 165 5 = true := by decide +kernel

private theorem chk_p4_row170 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 170 5 = true := by decide +kernel

private theorem chk_p4_row175 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 175 5 = true := by decide +kernel

theorem chk_p4_group2 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 120 60 = true :=
  (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 120 30 30 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 120 15 15 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 120 5 10 chk_p4_row120 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 125 5 5 chk_p4_row125 chk_p4_row130)) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 135 5 10 chk_p4_row135 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 140 5 5 chk_p4_row140 chk_p4_row145))) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 150 15 15 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 150 5 10 chk_p4_row150 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 155 5 5 chk_p4_row155 chk_p4_row160)) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 165 5 10 chk_p4_row165 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 170 5 5 chk_p4_row170 chk_p4_row175))))

end
end DistinctLinKMP5
