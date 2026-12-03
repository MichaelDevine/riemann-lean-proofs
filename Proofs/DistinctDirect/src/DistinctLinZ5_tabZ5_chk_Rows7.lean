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
private theorem tabZ5_chk_row420 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 420 5 = true := by decide +kernel

private theorem tabZ5_chk_row425 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 425 5 = true := by decide +kernel

private theorem tabZ5_chk_row430 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 430 5 = true := by decide +kernel

private theorem tabZ5_chk_row435 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 435 5 = true := by decide +kernel

private theorem tabZ5_chk_row440 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 440 5 = true := by decide +kernel

private theorem tabZ5_chk_row445 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 445 5 = true := by decide +kernel

private theorem tabZ5_chk_row450 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 450 5 = true := by decide +kernel

private theorem tabZ5_chk_row455 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 455 5 = true := by decide +kernel

private theorem tabZ5_chk_row460 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 460 5 = true := by decide +kernel

private theorem tabZ5_chk_row465 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 465 5 = true := by decide +kernel

private theorem tabZ5_chk_row470 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 470 5 = true := by decide +kernel

private theorem tabZ5_chk_row475 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 475 5 = true := by decide +kernel

theorem tabZ5_chk_group7 : affBatch tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 420 60 = true :=
  (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 420 30 30 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 420 15 15 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 420 5 10 tabZ5_chk_row420 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 425 5 5 tabZ5_chk_row425 tabZ5_chk_row430)) (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 435 5 10 tabZ5_chk_row435 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 440 5 5 tabZ5_chk_row440 tabZ5_chk_row445))) (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 450 15 15 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 450 5 10 tabZ5_chk_row450 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 455 5 5 tabZ5_chk_row455 tabZ5_chk_row460)) (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 465 5 10 tabZ5_chk_row465 (affBatchJoin tabZ5Dist DistinctBankData_Z5.sym_Z5 sRFwd lRFwd 470 5 5 tabZ5_chk_row470 tabZ5_chk_row475))))

end
end DistinctLinZ5
