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
private theorem chk_p3_row420 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 420 5 = true := by decide +kernel

private theorem chk_p3_row425 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 425 5 = true := by decide +kernel

private theorem chk_p3_row430 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 430 5 = true := by decide +kernel

private theorem chk_p3_row435 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 435 5 = true := by decide +kernel

private theorem chk_p3_row440 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 440 5 = true := by decide +kernel

private theorem chk_p3_row445 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 445 5 = true := by decide +kernel

private theorem chk_p3_row450 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 450 5 = true := by decide +kernel

private theorem chk_p3_row455 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 455 5 = true := by decide +kernel

private theorem chk_p3_row460 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 460 5 = true := by decide +kernel

private theorem chk_p3_row465 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 465 5 = true := by decide +kernel

private theorem chk_p3_row470 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 470 5 = true := by decide +kernel

private theorem chk_p3_row475 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 475 5 = true := by decide +kernel

theorem chk_p3_group7 : affBatch false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 420 60 = true :=
  (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 420 30 30 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 420 15 15 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 420 5 10 chk_p3_row420 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 425 5 5 chk_p3_row425 chk_p3_row430)) (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 435 5 10 chk_p3_row435 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 440 5 5 chk_p3_row440 chk_p3_row445))) (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 450 15 15 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 450 5 10 chk_p3_row450 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 455 5 5 chk_p3_row455 chk_p3_row460)) (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 465 5 10 chk_p3_row465 (affBatchJoin false c_w3_denDist5 tabP3Dist tabKDist tabZ3Dist 470 5 5 chk_p3_row470 chk_p3_row475))))

end
end DistinctLinKMP5
