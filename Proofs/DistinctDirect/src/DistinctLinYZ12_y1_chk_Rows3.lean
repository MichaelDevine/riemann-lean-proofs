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
private theorem y1_chk_row180 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 180 5 = true := by decide +kernel

private theorem y1_chk_row185 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 185 5 = true := by decide +kernel

private theorem y1_chk_row190 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 190 5 = true := by decide +kernel

private theorem y1_chk_row195 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 195 5 = true := by decide +kernel

private theorem y1_chk_row200 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 200 5 = true := by decide +kernel

private theorem y1_chk_row205 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 205 5 = true := by decide +kernel

private theorem y1_chk_row210 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 210 5 = true := by decide +kernel

private theorem y1_chk_row215 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 215 5 = true := by decide +kernel

private theorem y1_chk_row220 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 220 5 = true := by decide +kernel

private theorem y1_chk_row225 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 225 5 = true := by decide +kernel

private theorem y1_chk_row230 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 230 5 = true := by decide +kernel

private theorem y1_chk_row235 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 235 5 = true := by decide +kernel

theorem y1_chk_group3 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 180 60 = true :=
  (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 180 30 30 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 180 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 180 5 10 y1_chk_row180 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 185 5 5 y1_chk_row185 y1_chk_row190)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 195 5 10 y1_chk_row195 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 200 5 5 y1_chk_row200 y1_chk_row205))) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 210 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 210 5 10 y1_chk_row210 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 215 5 5 y1_chk_row215 y1_chk_row220)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 225 5 10 y1_chk_row225 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 230 5 5 y1_chk_row230 y1_chk_row235))))

end
end DistinctLinYZ12
