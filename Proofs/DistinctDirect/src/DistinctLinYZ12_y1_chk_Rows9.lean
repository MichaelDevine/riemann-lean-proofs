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
private theorem y1_chk_row540 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 540 5 = true := by decide +kernel

private theorem y1_chk_row545 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 545 5 = true := by decide +kernel

private theorem y1_chk_row550 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 550 5 = true := by decide +kernel

private theorem y1_chk_row555 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 555 5 = true := by decide +kernel

private theorem y1_chk_row560 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 560 5 = true := by decide +kernel

private theorem y1_chk_row565 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 565 5 = true := by decide +kernel

private theorem y1_chk_row570 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 570 5 = true := by decide +kernel

private theorem y1_chk_row575 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 575 5 = true := by decide +kernel

theorem y1_chk_group9 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 540 40 = true :=
  (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 540 20 20 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 540 10 10 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 540 5 5 y1_chk_row540 y1_chk_row545) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 550 5 5 y1_chk_row550 y1_chk_row555)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 560 10 10 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 560 5 5 y1_chk_row560 y1_chk_row565) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 570 5 5 y1_chk_row570 y1_chk_row575)))

end
end DistinctLinYZ12
