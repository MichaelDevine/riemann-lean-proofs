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
private theorem y1_chk_row300 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 300 5 = true := by decide +kernel

private theorem y1_chk_row305 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 305 5 = true := by decide +kernel

private theorem y1_chk_row310 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 310 5 = true := by decide +kernel

private theorem y1_chk_row315 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 315 5 = true := by decide +kernel

private theorem y1_chk_row320 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 320 5 = true := by decide +kernel

private theorem y1_chk_row325 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 325 5 = true := by decide +kernel

private theorem y1_chk_row330 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 330 5 = true := by decide +kernel

private theorem y1_chk_row335 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 335 5 = true := by decide +kernel

private theorem y1_chk_row340 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 340 5 = true := by decide +kernel

private theorem y1_chk_row345 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 345 5 = true := by decide +kernel

private theorem y1_chk_row350 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 350 5 = true := by decide +kernel

private theorem y1_chk_row355 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 355 5 = true := by decide +kernel

theorem y1_chk_group5 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 300 60 = true :=
  (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 300 30 30 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 300 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 300 5 10 y1_chk_row300 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 305 5 5 y1_chk_row305 y1_chk_row310)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 315 5 10 y1_chk_row315 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 320 5 5 y1_chk_row320 y1_chk_row325))) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 330 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 330 5 10 y1_chk_row330 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 335 5 5 y1_chk_row335 y1_chk_row340)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 345 5 10 y1_chk_row345 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 350 5 5 y1_chk_row350 y1_chk_row355))))

end
end DistinctLinYZ12
