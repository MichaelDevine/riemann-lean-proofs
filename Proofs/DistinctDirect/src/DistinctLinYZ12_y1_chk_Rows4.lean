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
private theorem y1_chk_row240 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 240 5 = true := by decide +kernel

private theorem y1_chk_row245 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 245 5 = true := by decide +kernel

private theorem y1_chk_row250 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 250 5 = true := by decide +kernel

private theorem y1_chk_row255 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 255 5 = true := by decide +kernel

private theorem y1_chk_row260 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 260 5 = true := by decide +kernel

private theorem y1_chk_row265 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 265 5 = true := by decide +kernel

private theorem y1_chk_row270 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 270 5 = true := by decide +kernel

private theorem y1_chk_row275 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 275 5 = true := by decide +kernel

private theorem y1_chk_row280 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 280 5 = true := by decide +kernel

private theorem y1_chk_row285 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 285 5 = true := by decide +kernel

private theorem y1_chk_row290 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 290 5 = true := by decide +kernel

private theorem y1_chk_row295 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 295 5 = true := by decide +kernel

theorem y1_chk_group4 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 240 60 = true :=
  (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 240 30 30 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 240 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 240 5 10 y1_chk_row240 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 245 5 5 y1_chk_row245 y1_chk_row250)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 255 5 10 y1_chk_row255 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 260 5 5 y1_chk_row260 y1_chk_row265))) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 270 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 270 5 10 y1_chk_row270 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 275 5 5 y1_chk_row275 y1_chk_row280)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 285 5 10 y1_chk_row285 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 290 5 5 y1_chk_row290 y1_chk_row295))))

end
end DistinctLinYZ12
