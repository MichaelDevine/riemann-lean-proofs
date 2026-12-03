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
private theorem chk_p3_row300 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 300 5 = true := by decide +kernel

private theorem chk_p3_row305 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 305 5 = true := by decide +kernel

private theorem chk_p3_row310 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 310 5 = true := by decide +kernel

private theorem chk_p3_row315 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 315 5 = true := by decide +kernel

private theorem chk_p3_row320 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 320 5 = true := by decide +kernel

private theorem chk_p3_row325 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 325 5 = true := by decide +kernel

private theorem chk_p3_row330 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 330 5 = true := by decide +kernel

private theorem chk_p3_row335 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 335 5 = true := by decide +kernel

private theorem chk_p3_row340 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 340 5 = true := by decide +kernel

private theorem chk_p3_row345 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 345 5 = true := by decide +kernel

private theorem chk_p3_row350 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 350 5 = true := by decide +kernel

private theorem chk_p3_row355 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 355 5 = true := by decide +kernel

theorem chk_p3_group5 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 300 60 = true :=
  (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 300 30 30 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 300 15 15 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 300 5 10 chk_p3_row300 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 305 5 5 chk_p3_row305 chk_p3_row310)) (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 315 5 10 chk_p3_row315 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 320 5 5 chk_p3_row320 chk_p3_row325))) (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 330 15 15 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 330 5 10 chk_p3_row330 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 335 5 5 chk_p3_row335 chk_p3_row340)) (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 345 5 10 chk_p3_row345 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 350 5 5 chk_p3_row350 chk_p3_row355))))

end
end DistinctLinKMP5
