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
private theorem chk_p4_row180 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 180 5 = true := by decide +kernel

private theorem chk_p4_row185 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 185 5 = true := by decide +kernel

private theorem chk_p4_row190 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 190 5 = true := by decide +kernel

private theorem chk_p4_row195 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 195 5 = true := by decide +kernel

private theorem chk_p4_row200 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 200 5 = true := by decide +kernel

private theorem chk_p4_row205 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 205 5 = true := by decide +kernel

private theorem chk_p4_row210 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 210 5 = true := by decide +kernel

private theorem chk_p4_row215 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 215 5 = true := by decide +kernel

private theorem chk_p4_row220 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 220 5 = true := by decide +kernel

private theorem chk_p4_row225 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 225 5 = true := by decide +kernel

private theorem chk_p4_row230 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 230 5 = true := by decide +kernel

private theorem chk_p4_row235 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 235 5 = true := by decide +kernel

theorem chk_p4_group3 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 180 60 = true :=
  (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 180 30 30 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 180 15 15 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 180 5 10 chk_p4_row180 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 185 5 5 chk_p4_row185 chk_p4_row190)) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 195 5 10 chk_p4_row195 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 200 5 5 chk_p4_row200 chk_p4_row205))) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 210 15 15 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 210 5 10 chk_p4_row210 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 215 5 5 chk_p4_row215 chk_p4_row220)) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 225 5 10 chk_p4_row225 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 230 5 5 chk_p4_row230 chk_p4_row235))))

end
end DistinctLinKMP5
