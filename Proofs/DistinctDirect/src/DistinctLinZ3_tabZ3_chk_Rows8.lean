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
private theorem tabZ3_chk_row480 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 480 5 = true := by decide +kernel

private theorem tabZ3_chk_row485 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 485 5 = true := by decide +kernel

private theorem tabZ3_chk_row490 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 490 5 = true := by decide +kernel

private theorem tabZ3_chk_row495 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 495 5 = true := by decide +kernel

private theorem tabZ3_chk_row500 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 500 5 = true := by decide +kernel

private theorem tabZ3_chk_row505 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 505 5 = true := by decide +kernel

private theorem tabZ3_chk_row510 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 510 5 = true := by decide +kernel

private theorem tabZ3_chk_row515 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 515 5 = true := by decide +kernel

private theorem tabZ3_chk_row520 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 520 5 = true := by decide +kernel

private theorem tabZ3_chk_row525 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 525 5 = true := by decide +kernel

private theorem tabZ3_chk_row530 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 530 5 = true := by decide +kernel

private theorem tabZ3_chk_row535 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 535 5 = true := by decide +kernel

theorem tabZ3_chk_group8 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 480 60 = true :=
  (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 480 30 30 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 480 15 15 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 480 5 10 tabZ3_chk_row480 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 485 5 5 tabZ3_chk_row485 tabZ3_chk_row490)) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 495 5 10 tabZ3_chk_row495 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 500 5 5 tabZ3_chk_row500 tabZ3_chk_row505))) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 510 15 15 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 510 5 10 tabZ3_chk_row510 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 515 5 5 tabZ3_chk_row515 tabZ3_chk_row520)) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 525 5 10 tabZ3_chk_row525 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 530 5 5 tabZ3_chk_row530 tabZ3_chk_row535))))

end
end DistinctLinZ3
