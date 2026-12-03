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
private theorem tabZ5_chk_row240 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 240 5 = true := by decide +kernel

private theorem tabZ5_chk_row245 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 245 5 = true := by decide +kernel

private theorem tabZ5_chk_row250 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 250 5 = true := by decide +kernel

private theorem tabZ5_chk_row255 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 255 5 = true := by decide +kernel

private theorem tabZ5_chk_row260 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 260 5 = true := by decide +kernel

private theorem tabZ5_chk_row265 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 265 5 = true := by decide +kernel

private theorem tabZ5_chk_row270 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 270 5 = true := by decide +kernel

private theorem tabZ5_chk_row275 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 275 5 = true := by decide +kernel

private theorem tabZ5_chk_row280 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 280 5 = true := by decide +kernel

private theorem tabZ5_chk_row285 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 285 5 = true := by decide +kernel

private theorem tabZ5_chk_row290 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 290 5 = true := by decide +kernel

private theorem tabZ5_chk_row295 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 295 5 = true := by decide +kernel

theorem tabZ5_chk_group4 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 240 60 = true :=
  (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 240 30 30 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 240 15 15 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 240 5 10 tabZ5_chk_row240 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 245 5 5 tabZ5_chk_row245 tabZ5_chk_row250)) (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 255 5 10 tabZ5_chk_row255 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 260 5 5 tabZ5_chk_row260 tabZ5_chk_row265))) (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 270 15 15 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 270 5 10 tabZ5_chk_row270 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 275 5 5 tabZ5_chk_row275 tabZ5_chk_row280)) (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 285 5 10 tabZ5_chk_row285 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 290 5 5 tabZ5_chk_row290 tabZ5_chk_row295))))

end
end DistinctLinZ5
