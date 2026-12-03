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
private theorem tabZ3_chk_row540 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 540 5 = true := by decide +kernel

private theorem tabZ3_chk_row545 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 545 5 = true := by decide +kernel

private theorem tabZ3_chk_row550 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 550 5 = true := by decide +kernel

private theorem tabZ3_chk_row555 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 555 5 = true := by decide +kernel

private theorem tabZ3_chk_row560 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 560 5 = true := by decide +kernel

private theorem tabZ3_chk_row565 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 565 5 = true := by decide +kernel

private theorem tabZ3_chk_row570 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 570 5 = true := by decide +kernel

private theorem tabZ3_chk_row575 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 575 5 = true := by decide +kernel

theorem tabZ3_chk_group9 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 540 40 = true :=
  (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 540 20 20 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 540 10 10 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 540 5 5 tabZ3_chk_row540 tabZ3_chk_row545) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 550 5 5 tabZ3_chk_row550 tabZ3_chk_row555)) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 560 10 10 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 560 5 5 tabZ3_chk_row560 tabZ3_chk_row565) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 570 5 5 tabZ3_chk_row570 tabZ3_chk_row575)))

end
end DistinctLinZ3
