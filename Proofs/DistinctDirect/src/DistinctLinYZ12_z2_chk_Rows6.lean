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
private theorem z2_chk_row360 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 360 5 = true := by decide +kernel

private theorem z2_chk_row365 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 365 5 = true := by decide +kernel

private theorem z2_chk_row370 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 370 5 = true := by decide +kernel

private theorem z2_chk_row375 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 375 5 = true := by decide +kernel

private theorem z2_chk_row380 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 380 5 = true := by decide +kernel

private theorem z2_chk_row385 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 385 5 = true := by decide +kernel

private theorem z2_chk_row390 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 390 5 = true := by decide +kernel

private theorem z2_chk_row395 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 395 5 = true := by decide +kernel

private theorem z2_chk_row400 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 400 5 = true := by decide +kernel

private theorem z2_chk_row405 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 405 5 = true := by decide +kernel

private theorem z2_chk_row410 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 410 5 = true := by decide +kernel

private theorem z2_chk_row415 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 415 5 = true := by decide +kernel

theorem z2_chk_group6 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 360 60 = true :=
  (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 360 30 30 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 360 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 360 5 10 z2_chk_row360 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 365 5 5 z2_chk_row365 z2_chk_row370)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 375 5 10 z2_chk_row375 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 380 5 5 z2_chk_row380 z2_chk_row385))) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 390 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 390 5 10 z2_chk_row390 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 395 5 5 z2_chk_row395 z2_chk_row400)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 405 5 10 z2_chk_row405 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 410 5 5 z2_chk_row410 z2_chk_row415))))

end
end DistinctLinYZ12
