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
private theorem z2_chk_row180 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 180 5 = true := by decide +kernel

private theorem z2_chk_row185 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 185 5 = true := by decide +kernel

private theorem z2_chk_row190 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 190 5 = true := by decide +kernel

private theorem z2_chk_row195 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 195 5 = true := by decide +kernel

private theorem z2_chk_row200 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 200 5 = true := by decide +kernel

private theorem z2_chk_row205 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 205 5 = true := by decide +kernel

private theorem z2_chk_row210 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 210 5 = true := by decide +kernel

private theorem z2_chk_row215 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 215 5 = true := by decide +kernel

private theorem z2_chk_row220 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 220 5 = true := by decide +kernel

private theorem z2_chk_row225 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 225 5 = true := by decide +kernel

private theorem z2_chk_row230 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 230 5 = true := by decide +kernel

private theorem z2_chk_row235 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 235 5 = true := by decide +kernel

theorem z2_chk_group3 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 180 60 = true :=
  (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 180 30 30 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 180 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 180 5 10 z2_chk_row180 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 185 5 5 z2_chk_row185 z2_chk_row190)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 195 5 10 z2_chk_row195 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 200 5 5 z2_chk_row200 z2_chk_row205))) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 210 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 210 5 10 z2_chk_row210 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 215 5 5 z2_chk_row215 z2_chk_row220)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 225 5 10 z2_chk_row225 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 230 5 5 z2_chk_row230 z2_chk_row235))))

end
end DistinctLinYZ12
