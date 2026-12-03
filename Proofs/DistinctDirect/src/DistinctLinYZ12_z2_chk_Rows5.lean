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
private theorem z2_chk_row300 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 300 5 = true := by decide +kernel

private theorem z2_chk_row305 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 305 5 = true := by decide +kernel

private theorem z2_chk_row310 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 310 5 = true := by decide +kernel

private theorem z2_chk_row315 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 315 5 = true := by decide +kernel

private theorem z2_chk_row320 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 320 5 = true := by decide +kernel

private theorem z2_chk_row325 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 325 5 = true := by decide +kernel

private theorem z2_chk_row330 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 330 5 = true := by decide +kernel

private theorem z2_chk_row335 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 335 5 = true := by decide +kernel

private theorem z2_chk_row340 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 340 5 = true := by decide +kernel

private theorem z2_chk_row345 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 345 5 = true := by decide +kernel

private theorem z2_chk_row350 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 350 5 = true := by decide +kernel

private theorem z2_chk_row355 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 355 5 = true := by decide +kernel

theorem z2_chk_group5 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 300 60 = true :=
  (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 300 30 30 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 300 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 300 5 10 z2_chk_row300 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 305 5 5 z2_chk_row305 z2_chk_row310)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 315 5 10 z2_chk_row315 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 320 5 5 z2_chk_row320 z2_chk_row325))) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 330 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 330 5 10 z2_chk_row330 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 335 5 5 z2_chk_row335 z2_chk_row340)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 345 5 10 z2_chk_row345 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 350 5 5 z2_chk_row350 z2_chk_row355))))

end
end DistinctLinYZ12
