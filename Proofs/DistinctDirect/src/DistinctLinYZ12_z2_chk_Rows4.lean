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
private theorem z2_chk_row240 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 240 5 = true := by decide +kernel

private theorem z2_chk_row245 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 245 5 = true := by decide +kernel

private theorem z2_chk_row250 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 250 5 = true := by decide +kernel

private theorem z2_chk_row255 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 255 5 = true := by decide +kernel

private theorem z2_chk_row260 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 260 5 = true := by decide +kernel

private theorem z2_chk_row265 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 265 5 = true := by decide +kernel

private theorem z2_chk_row270 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 270 5 = true := by decide +kernel

private theorem z2_chk_row275 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 275 5 = true := by decide +kernel

private theorem z2_chk_row280 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 280 5 = true := by decide +kernel

private theorem z2_chk_row285 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 285 5 = true := by decide +kernel

private theorem z2_chk_row290 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 290 5 = true := by decide +kernel

private theorem z2_chk_row295 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 295 5 = true := by decide +kernel

theorem z2_chk_group4 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 240 60 = true :=
  (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 240 30 30 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 240 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 240 5 10 z2_chk_row240 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 245 5 5 z2_chk_row245 z2_chk_row250)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 255 5 10 z2_chk_row255 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 260 5 5 z2_chk_row260 z2_chk_row265))) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 270 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 270 5 10 z2_chk_row270 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 275 5 5 z2_chk_row275 z2_chk_row280)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 285 5 10 z2_chk_row285 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 290 5 5 z2_chk_row290 z2_chk_row295))))

end
end DistinctLinYZ12
