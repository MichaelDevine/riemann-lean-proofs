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
private theorem y1_chk_row480 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 480 5 = true := by decide +kernel

private theorem y1_chk_row485 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 485 5 = true := by decide +kernel

private theorem y1_chk_row490 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 490 5 = true := by decide +kernel

private theorem y1_chk_row495 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 495 5 = true := by decide +kernel

private theorem y1_chk_row500 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 500 5 = true := by decide +kernel

private theorem y1_chk_row505 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 505 5 = true := by decide +kernel

private theorem y1_chk_row510 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 510 5 = true := by decide +kernel

private theorem y1_chk_row515 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 515 5 = true := by decide +kernel

private theorem y1_chk_row520 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 520 5 = true := by decide +kernel

private theorem y1_chk_row525 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 525 5 = true := by decide +kernel

private theorem y1_chk_row530 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 530 5 = true := by decide +kernel

private theorem y1_chk_row535 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 535 5 = true := by decide +kernel

theorem y1_chk_group8 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 480 60 = true :=
  (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 480 30 30 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 480 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 480 5 10 y1_chk_row480 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 485 5 5 y1_chk_row485 y1_chk_row490)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 495 5 10 y1_chk_row495 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 500 5 5 y1_chk_row500 y1_chk_row505))) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 510 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 510 5 10 y1_chk_row510 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 515 5 5 y1_chk_row515 y1_chk_row520)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 525 5 10 y1_chk_row525 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 530 5 5 y1_chk_row530 y1_chk_row535))))

end
end DistinctLinYZ12
