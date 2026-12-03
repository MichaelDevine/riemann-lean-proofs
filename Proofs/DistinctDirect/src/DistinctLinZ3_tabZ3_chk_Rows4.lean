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
private theorem tabZ3_chk_row240 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 240 5 = true := by decide +kernel

private theorem tabZ3_chk_row245 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 245 5 = true := by decide +kernel

private theorem tabZ3_chk_row250 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 250 5 = true := by decide +kernel

private theorem tabZ3_chk_row255 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 255 5 = true := by decide +kernel

private theorem tabZ3_chk_row260 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 260 5 = true := by decide +kernel

private theorem tabZ3_chk_row265 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 265 5 = true := by decide +kernel

private theorem tabZ3_chk_row270 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 270 5 = true := by decide +kernel

private theorem tabZ3_chk_row275 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 275 5 = true := by decide +kernel

private theorem tabZ3_chk_row280 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 280 5 = true := by decide +kernel

private theorem tabZ3_chk_row285 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 285 5 = true := by decide +kernel

private theorem tabZ3_chk_row290 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 290 5 = true := by decide +kernel

private theorem tabZ3_chk_row295 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 295 5 = true := by decide +kernel

theorem tabZ3_chk_group4 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 240 60 = true :=
  (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 240 30 30 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 240 15 15 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 240 5 10 tabZ3_chk_row240 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 245 5 5 tabZ3_chk_row245 tabZ3_chk_row250)) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 255 5 10 tabZ3_chk_row255 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 260 5 5 tabZ3_chk_row260 tabZ3_chk_row265))) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 270 15 15 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 270 5 10 tabZ3_chk_row270 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 275 5 5 tabZ3_chk_row275 tabZ3_chk_row280)) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 285 5 10 tabZ3_chk_row285 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 290 5 5 tabZ3_chk_row290 tabZ3_chk_row295))))

end
end DistinctLinZ3
