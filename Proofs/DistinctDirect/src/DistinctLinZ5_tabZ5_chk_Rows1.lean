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
private theorem tabZ5_chk_row60 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 60 5 = true := by decide +kernel

private theorem tabZ5_chk_row65 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 65 5 = true := by decide +kernel

private theorem tabZ5_chk_row70 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 70 5 = true := by decide +kernel

private theorem tabZ5_chk_row75 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 75 5 = true := by decide +kernel

private theorem tabZ5_chk_row80 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 80 5 = true := by decide +kernel

private theorem tabZ5_chk_row85 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 85 5 = true := by decide +kernel

private theorem tabZ5_chk_row90 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 90 5 = true := by decide +kernel

private theorem tabZ5_chk_row95 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 95 5 = true := by decide +kernel

private theorem tabZ5_chk_row100 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 100 5 = true := by decide +kernel

private theorem tabZ5_chk_row105 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 105 5 = true := by decide +kernel

private theorem tabZ5_chk_row110 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 110 5 = true := by decide +kernel

private theorem tabZ5_chk_row115 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 115 5 = true := by decide +kernel

theorem tabZ5_chk_group1 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 60 60 = true :=
  (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 60 30 30 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 60 15 15 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 60 5 10 tabZ5_chk_row60 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 65 5 5 tabZ5_chk_row65 tabZ5_chk_row70)) (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 75 5 10 tabZ5_chk_row75 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 80 5 5 tabZ5_chk_row80 tabZ5_chk_row85))) (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 90 15 15 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 90 5 10 tabZ5_chk_row90 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 95 5 5 tabZ5_chk_row95 tabZ5_chk_row100)) (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 105 5 10 tabZ5_chk_row105 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 110 5 5 tabZ5_chk_row110 tabZ5_chk_row115))))

end
end DistinctLinZ5
