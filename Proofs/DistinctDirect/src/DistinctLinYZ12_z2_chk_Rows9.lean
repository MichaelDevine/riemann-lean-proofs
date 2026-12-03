/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` row-wise linear checks for `tabY1Dist` and `tabZ2Dist`. Apache-2.0. -/
import DistinctLinYZ12_AffineCore
namespace DistinctLinYZ12
open Frontier580Finite5 FrontierPriceTrial5 DistinctTrial5 Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem z2_chk_row540 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 540 5 = true := by decide +kernel

private theorem z2_chk_row545 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 545 5 = true := by decide +kernel

private theorem z2_chk_row550 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 550 5 = true := by decide +kernel

private theorem z2_chk_row555 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 555 5 = true := by decide +kernel

private theorem z2_chk_row560 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 560 5 = true := by decide +kernel

private theorem z2_chk_row565 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 565 5 = true := by decide +kernel

private theorem z2_chk_row570 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 570 5 = true := by decide +kernel

private theorem z2_chk_row575 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 575 5 = true := by decide +kernel

theorem z2_chk_group9 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 540 40 = true :=
  (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 540 20 20 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 540 10 10 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 540 5 5 z2_chk_row540 z2_chk_row545) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 550 5 5 z2_chk_row550 z2_chk_row555)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 560 10 10 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 560 5 5 z2_chk_row560 z2_chk_row565) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 570 5 5 z2_chk_row570 z2_chk_row575)))

end
end DistinctLinYZ12
