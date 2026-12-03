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
private theorem tabZ3_chk_row300 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 300 5 = true := by decide +kernel

private theorem tabZ3_chk_row305 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 305 5 = true := by decide +kernel

private theorem tabZ3_chk_row310 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 310 5 = true := by decide +kernel

private theorem tabZ3_chk_row315 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 315 5 = true := by decide +kernel

private theorem tabZ3_chk_row320 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 320 5 = true := by decide +kernel

private theorem tabZ3_chk_row325 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 325 5 = true := by decide +kernel

private theorem tabZ3_chk_row330 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 330 5 = true := by decide +kernel

private theorem tabZ3_chk_row335 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 335 5 = true := by decide +kernel

private theorem tabZ3_chk_row340 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 340 5 = true := by decide +kernel

private theorem tabZ3_chk_row345 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 345 5 = true := by decide +kernel

private theorem tabZ3_chk_row350 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 350 5 = true := by decide +kernel

private theorem tabZ3_chk_row355 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 355 5 = true := by decide +kernel

theorem tabZ3_chk_group5 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 300 60 = true :=
  (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 300 30 30 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 300 15 15 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 300 5 10 tabZ3_chk_row300 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 305 5 5 tabZ3_chk_row305 tabZ3_chk_row310)) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 315 5 10 tabZ3_chk_row315 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 320 5 5 tabZ3_chk_row320 tabZ3_chk_row325))) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 330 15 15 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 330 5 10 tabZ3_chk_row330 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 335 5 5 tabZ3_chk_row335 tabZ3_chk_row340)) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 345 5 10 tabZ3_chk_row345 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 350 5 5 tabZ3_chk_row350 tabZ3_chk_row355))))

end
end DistinctLinZ3
