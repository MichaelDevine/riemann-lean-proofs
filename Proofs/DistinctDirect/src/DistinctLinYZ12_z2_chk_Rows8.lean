/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` row-wise linear checks for `tabY1Dist` and `tabZ2Dist`. Apache-2.0. -/
import DistinctLinYZ12_AffineCore
namespace DistinctLinYZ12
open Frontier580Finite5 FrontierPriceTrial5 DistinctTrial5 Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem z2_chk_row480 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 480 5 = true := by decide +kernel

private theorem z2_chk_row485 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 485 5 = true := by decide +kernel

private theorem z2_chk_row490 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 490 5 = true := by decide +kernel

private theorem z2_chk_row495 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 495 5 = true := by decide +kernel

private theorem z2_chk_row500 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 500 5 = true := by decide +kernel

private theorem z2_chk_row505 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 505 5 = true := by decide +kernel

private theorem z2_chk_row510 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 510 5 = true := by decide +kernel

private theorem z2_chk_row515 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 515 5 = true := by decide +kernel

private theorem z2_chk_row520 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 520 5 = true := by decide +kernel

private theorem z2_chk_row525 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 525 5 = true := by decide +kernel

private theorem z2_chk_row530 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 530 5 = true := by decide +kernel

private theorem z2_chk_row535 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 535 5 = true := by decide +kernel

theorem z2_chk_group8 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 480 60 = true :=
  (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 480 30 30 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 480 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 480 5 10 z2_chk_row480 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 485 5 5 z2_chk_row485 z2_chk_row490)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 495 5 10 z2_chk_row495 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 500 5 5 z2_chk_row500 z2_chk_row505))) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 510 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 510 5 10 z2_chk_row510 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 515 5 5 z2_chk_row515 z2_chk_row520)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 525 5 10 z2_chk_row525 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 530 5 5 z2_chk_row530 z2_chk_row535))))

end
end DistinctLinYZ12
