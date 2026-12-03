/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` row-wise verification of `tabZ5Dist = 100 * sym_Z5 + scaleFwdToDen5 * (sRFwd + lRFwd)`. Apache-2.0. -/
import DistinctLinZ5_AffineCore
namespace DistinctLinZ5
open Frontier580Finite5 DistinctTrial5 FrontierFwd5Data Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem tabZ5_chk_row360 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 360 5 = true := by decide +kernel

private theorem tabZ5_chk_row365 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 365 5 = true := by decide +kernel

private theorem tabZ5_chk_row370 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 370 5 = true := by decide +kernel

private theorem tabZ5_chk_row375 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 375 5 = true := by decide +kernel

private theorem tabZ5_chk_row380 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 380 5 = true := by decide +kernel

private theorem tabZ5_chk_row385 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 385 5 = true := by decide +kernel

private theorem tabZ5_chk_row390 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 390 5 = true := by decide +kernel

private theorem tabZ5_chk_row395 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 395 5 = true := by decide +kernel

private theorem tabZ5_chk_row400 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 400 5 = true := by decide +kernel

private theorem tabZ5_chk_row405 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 405 5 = true := by decide +kernel

private theorem tabZ5_chk_row410 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 410 5 = true := by decide +kernel

private theorem tabZ5_chk_row415 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 415 5 = true := by decide +kernel

theorem tabZ5_chk_group6 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 360 60 = true :=
  (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 360 30 30 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 360 15 15 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 360 5 10 tabZ5_chk_row360 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 365 5 5 tabZ5_chk_row365 tabZ5_chk_row370)) (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 375 5 10 tabZ5_chk_row375 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 380 5 5 tabZ5_chk_row380 tabZ5_chk_row385))) (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 390 15 15 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 390 5 10 tabZ5_chk_row390 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 395 5 5 tabZ5_chk_row395 tabZ5_chk_row400)) (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 405 5 10 tabZ5_chk_row405 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 410 5 5 tabZ5_chk_row410 tabZ5_chk_row415))))

end
end DistinctLinZ5
