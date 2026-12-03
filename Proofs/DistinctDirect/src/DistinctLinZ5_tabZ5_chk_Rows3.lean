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
private theorem tabZ5_chk_row180 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 180 5 = true := by decide +kernel

private theorem tabZ5_chk_row185 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 185 5 = true := by decide +kernel

private theorem tabZ5_chk_row190 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 190 5 = true := by decide +kernel

private theorem tabZ5_chk_row195 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 195 5 = true := by decide +kernel

private theorem tabZ5_chk_row200 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 200 5 = true := by decide +kernel

private theorem tabZ5_chk_row205 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 205 5 = true := by decide +kernel

private theorem tabZ5_chk_row210 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 210 5 = true := by decide +kernel

private theorem tabZ5_chk_row215 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 215 5 = true := by decide +kernel

private theorem tabZ5_chk_row220 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 220 5 = true := by decide +kernel

private theorem tabZ5_chk_row225 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 225 5 = true := by decide +kernel

private theorem tabZ5_chk_row230 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 230 5 = true := by decide +kernel

private theorem tabZ5_chk_row235 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 235 5 = true := by decide +kernel

theorem tabZ5_chk_group3 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 180 60 = true :=
  (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 180 30 30 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 180 15 15 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 180 5 10 tabZ5_chk_row180 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 185 5 5 tabZ5_chk_row185 tabZ5_chk_row190)) (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 195 5 10 tabZ5_chk_row195 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 200 5 5 tabZ5_chk_row200 tabZ5_chk_row205))) (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 210 15 15 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 210 5 10 tabZ5_chk_row210 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 215 5 5 tabZ5_chk_row215 tabZ5_chk_row220)) (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 225 5 10 tabZ5_chk_row225 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 230 5 5 tabZ5_chk_row230 tabZ5_chk_row235))))

end
end DistinctLinZ5
