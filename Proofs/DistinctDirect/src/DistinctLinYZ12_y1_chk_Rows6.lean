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
private theorem y1_chk_row360 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 360 5 = true := by decide +kernel

private theorem y1_chk_row365 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 365 5 = true := by decide +kernel

private theorem y1_chk_row370 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 370 5 = true := by decide +kernel

private theorem y1_chk_row375 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 375 5 = true := by decide +kernel

private theorem y1_chk_row380 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 380 5 = true := by decide +kernel

private theorem y1_chk_row385 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 385 5 = true := by decide +kernel

private theorem y1_chk_row390 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 390 5 = true := by decide +kernel

private theorem y1_chk_row395 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 395 5 = true := by decide +kernel

private theorem y1_chk_row400 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 400 5 = true := by decide +kernel

private theorem y1_chk_row405 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 405 5 = true := by decide +kernel

private theorem y1_chk_row410 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 410 5 = true := by decide +kernel

private theorem y1_chk_row415 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 415 5 = true := by decide +kernel

theorem y1_chk_group6 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 360 60 = true :=
  (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 360 30 30 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 360 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 360 5 10 y1_chk_row360 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 365 5 5 y1_chk_row365 y1_chk_row370)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 375 5 10 y1_chk_row375 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 380 5 5 y1_chk_row380 y1_chk_row385))) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 390 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 390 5 10 y1_chk_row390 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 395 5 5 y1_chk_row395 y1_chk_row400)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 405 5 10 y1_chk_row405 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 410 5 5 y1_chk_row410 y1_chk_row415))))

end
end DistinctLinYZ12
