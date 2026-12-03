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
private theorem y1_chk_row60 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 60 5 = true := by decide +kernel

private theorem y1_chk_row65 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 65 5 = true := by decide +kernel

private theorem y1_chk_row70 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 70 5 = true := by decide +kernel

private theorem y1_chk_row75 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 75 5 = true := by decide +kernel

private theorem y1_chk_row80 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 80 5 = true := by decide +kernel

private theorem y1_chk_row85 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 85 5 = true := by decide +kernel

private theorem y1_chk_row90 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 90 5 = true := by decide +kernel

private theorem y1_chk_row95 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 95 5 = true := by decide +kernel

private theorem y1_chk_row100 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 100 5 = true := by decide +kernel

private theorem y1_chk_row105 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 105 5 = true := by decide +kernel

private theorem y1_chk_row110 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 110 5 = true := by decide +kernel

private theorem y1_chk_row115 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 115 5 = true := by decide +kernel

theorem y1_chk_group1 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 60 60 = true :=
  (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 60 30 30 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 60 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 60 5 10 y1_chk_row60 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 65 5 5 y1_chk_row65 y1_chk_row70)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 75 5 10 y1_chk_row75 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 80 5 5 y1_chk_row80 y1_chk_row85))) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 90 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 90 5 10 y1_chk_row90 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 95 5 5 y1_chk_row95 y1_chk_row100)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 105 5 10 y1_chk_row105 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 110 5 5 y1_chk_row110 y1_chk_row115))))

end
end DistinctLinYZ12
