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
private theorem chk_p4_row480 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 480 5 = true := by decide +kernel

private theorem chk_p4_row485 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 485 5 = true := by decide +kernel

private theorem chk_p4_row490 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 490 5 = true := by decide +kernel

private theorem chk_p4_row495 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 495 5 = true := by decide +kernel

private theorem chk_p4_row500 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 500 5 = true := by decide +kernel

private theorem chk_p4_row505 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 505 5 = true := by decide +kernel

private theorem chk_p4_row510 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 510 5 = true := by decide +kernel

private theorem chk_p4_row515 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 515 5 = true := by decide +kernel

private theorem chk_p4_row520 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 520 5 = true := by decide +kernel

private theorem chk_p4_row525 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 525 5 = true := by decide +kernel

private theorem chk_p4_row530 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 530 5 = true := by decide +kernel

private theorem chk_p4_row535 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 535 5 = true := by decide +kernel

theorem chk_p4_group8 : affBatch false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 480 60 = true :=
  (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 480 30 30 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 480 15 15 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 480 5 10 chk_p4_row480 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 485 5 5 chk_p4_row485 chk_p4_row490)) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 495 5 10 chk_p4_row495 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 500 5 5 chk_p4_row500 chk_p4_row505))) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 510 15 15 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 510 5 10 chk_p4_row510 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 515 5 5 chk_p4_row515 chk_p4_row520)) (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 525 5 10 chk_p4_row525 (affBatchJoin false c_w4_denDist5 tabP4Dist tabKDist tabZ4Dist 530 5 5 chk_p4_row530 chk_p4_row535))))

end
end DistinctLinKMP5
