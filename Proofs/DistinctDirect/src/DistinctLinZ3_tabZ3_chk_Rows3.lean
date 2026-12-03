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
private theorem tabZ3_chk_row180 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 180 5 = true := by decide +kernel

private theorem tabZ3_chk_row185 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 185 5 = true := by decide +kernel

private theorem tabZ3_chk_row190 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 190 5 = true := by decide +kernel

private theorem tabZ3_chk_row195 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 195 5 = true := by decide +kernel

private theorem tabZ3_chk_row200 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 200 5 = true := by decide +kernel

private theorem tabZ3_chk_row205 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 205 5 = true := by decide +kernel

private theorem tabZ3_chk_row210 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 210 5 = true := by decide +kernel

private theorem tabZ3_chk_row215 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 215 5 = true := by decide +kernel

private theorem tabZ3_chk_row220 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 220 5 = true := by decide +kernel

private theorem tabZ3_chk_row225 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 225 5 = true := by decide +kernel

private theorem tabZ3_chk_row230 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 230 5 = true := by decide +kernel

private theorem tabZ3_chk_row235 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 235 5 = true := by decide +kernel

theorem tabZ3_chk_group3 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 180 60 = true :=
  (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 180 30 30 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 180 15 15 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 180 5 10 tabZ3_chk_row180 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 185 5 5 tabZ3_chk_row185 tabZ3_chk_row190)) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 195 5 10 tabZ3_chk_row195 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 200 5 5 tabZ3_chk_row200 tabZ3_chk_row205))) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 210 15 15 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 210 5 10 tabZ3_chk_row210 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 215 5 5 tabZ3_chk_row215 tabZ3_chk_row220)) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 225 5 10 tabZ3_chk_row225 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 230 5 5 tabZ3_chk_row230 tabZ3_chk_row235))))

end
end DistinctLinZ3
