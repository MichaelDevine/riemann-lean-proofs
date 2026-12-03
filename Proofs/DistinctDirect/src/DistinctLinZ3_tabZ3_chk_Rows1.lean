/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` row-wise verification of `tabZ3Dist = 100 * sym_Z3 + scaleFwdToDen5 * (sRFwd + lRFwd)`. Apache-2.0. -/
import DistinctLinZ3_AffineCore
namespace DistinctLinZ3
open Frontier580Finite5 DistinctTrial5 FrontierFwd5Data Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem tabZ3_chk_row60 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 60 5 = true := by decide +kernel

private theorem tabZ3_chk_row65 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 65 5 = true := by decide +kernel

private theorem tabZ3_chk_row70 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 70 5 = true := by decide +kernel

private theorem tabZ3_chk_row75 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 75 5 = true := by decide +kernel

private theorem tabZ3_chk_row80 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 80 5 = true := by decide +kernel

private theorem tabZ3_chk_row85 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 85 5 = true := by decide +kernel

private theorem tabZ3_chk_row90 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 90 5 = true := by decide +kernel

private theorem tabZ3_chk_row95 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 95 5 = true := by decide +kernel

private theorem tabZ3_chk_row100 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 100 5 = true := by decide +kernel

private theorem tabZ3_chk_row105 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 105 5 = true := by decide +kernel

private theorem tabZ3_chk_row110 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 110 5 = true := by decide +kernel

private theorem tabZ3_chk_row115 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 115 5 = true := by decide +kernel

theorem tabZ3_chk_group1 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 60 60 = true :=
  (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 60 30 30 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 60 15 15 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 60 5 10 tabZ3_chk_row60 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 65 5 5 tabZ3_chk_row65 tabZ3_chk_row70)) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 75 5 10 tabZ3_chk_row75 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 80 5 5 tabZ3_chk_row80 tabZ3_chk_row85))) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 90 15 15 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 90 5 10 tabZ3_chk_row90 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 95 5 5 tabZ3_chk_row95 tabZ3_chk_row100)) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 105 5 10 tabZ3_chk_row105 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 110 5 5 tabZ3_chk_row110 tabZ3_chk_row115))))

end
end DistinctLinZ3
