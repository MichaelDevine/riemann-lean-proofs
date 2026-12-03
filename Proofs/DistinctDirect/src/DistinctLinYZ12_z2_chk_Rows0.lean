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
private theorem z2_chk_row0 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 0 5 = true := by decide +kernel

private theorem z2_chk_row5 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 5 5 = true := by decide +kernel

private theorem z2_chk_row10 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 10 5 = true := by decide +kernel

private theorem z2_chk_row15 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 15 5 = true := by decide +kernel

private theorem z2_chk_row20 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 20 5 = true := by decide +kernel

private theorem z2_chk_row25 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 25 5 = true := by decide +kernel

private theorem z2_chk_row30 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 30 5 = true := by decide +kernel

private theorem z2_chk_row35 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 35 5 = true := by decide +kernel

private theorem z2_chk_row40 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 40 5 = true := by decide +kernel

private theorem z2_chk_row45 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 45 5 = true := by decide +kernel

private theorem z2_chk_row50 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 50 5 = true := by decide +kernel

private theorem z2_chk_row55 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 55 5 = true := by decide +kernel

theorem z2_chk_group0 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 0 60 = true :=
  (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 0 30 30 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 0 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 0 5 10 z2_chk_row0 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 5 5 5 z2_chk_row5 z2_chk_row10)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 15 5 10 z2_chk_row15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 20 5 5 z2_chk_row20 z2_chk_row25))) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 30 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 30 5 10 z2_chk_row30 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 35 5 5 z2_chk_row35 z2_chk_row40)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 45 5 10 z2_chk_row45 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 50 5 5 z2_chk_row50 z2_chk_row55))))

end
end DistinctLinYZ12
