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
private theorem chk_p4_row300 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 300 5 = true := by decide +kernel

private theorem chk_p4_row305 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 305 5 = true := by decide +kernel

private theorem chk_p4_row310 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 310 5 = true := by decide +kernel

private theorem chk_p4_row315 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 315 5 = true := by decide +kernel

private theorem chk_p4_row320 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 320 5 = true := by decide +kernel

private theorem chk_p4_row325 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 325 5 = true := by decide +kernel

private theorem chk_p4_row330 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 330 5 = true := by decide +kernel

private theorem chk_p4_row335 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 335 5 = true := by decide +kernel

private theorem chk_p4_row340 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 340 5 = true := by decide +kernel

private theorem chk_p4_row345 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 345 5 = true := by decide +kernel

private theorem chk_p4_row350 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 350 5 = true := by decide +kernel

private theorem chk_p4_row355 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 355 5 = true := by decide +kernel

theorem chk_p4_group5 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 300 60 = true :=
  (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 300 30 30 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 300 15 15 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 300 5 10 chk_p4_row300 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 305 5 5 chk_p4_row305 chk_p4_row310)) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 315 5 10 chk_p4_row315 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 320 5 5 chk_p4_row320 chk_p4_row325))) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 330 15 15 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 330 5 10 chk_p4_row330 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 335 5 5 chk_p4_row335 chk_p4_row340)) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 345 5 10 chk_p4_row345 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 350 5 5 chk_p4_row350 chk_p4_row355))))

end
end DistinctLinKMP5
