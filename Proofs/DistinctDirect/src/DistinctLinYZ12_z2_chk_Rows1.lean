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
private theorem z2_chk_row60 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 60 5 = true := by decide +kernel

private theorem z2_chk_row65 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 65 5 = true := by decide +kernel

private theorem z2_chk_row70 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 70 5 = true := by decide +kernel

private theorem z2_chk_row75 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 75 5 = true := by decide +kernel

private theorem z2_chk_row80 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 80 5 = true := by decide +kernel

private theorem z2_chk_row85 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 85 5 = true := by decide +kernel

private theorem z2_chk_row90 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 90 5 = true := by decide +kernel

private theorem z2_chk_row95 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 95 5 = true := by decide +kernel

private theorem z2_chk_row100 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 100 5 = true := by decide +kernel

private theorem z2_chk_row105 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 105 5 = true := by decide +kernel

private theorem z2_chk_row110 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 110 5 = true := by decide +kernel

private theorem z2_chk_row115 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 115 5 = true := by decide +kernel

theorem z2_chk_group1 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 60 60 = true :=
  (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 60 30 30 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 60 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 60 5 10 z2_chk_row60 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 65 5 5 z2_chk_row65 z2_chk_row70)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 75 5 10 z2_chk_row75 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 80 5 5 z2_chk_row80 z2_chk_row85))) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 90 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 90 5 10 z2_chk_row90 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 95 5 5 z2_chk_row95 z2_chk_row100)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 105 5 10 z2_chk_row105 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 110 5 5 z2_chk_row110 z2_chk_row115))))

end
end DistinctLinYZ12
