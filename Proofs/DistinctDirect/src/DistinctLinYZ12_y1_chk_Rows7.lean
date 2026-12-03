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
private theorem y1_chk_row420 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 420 5 = true := by decide +kernel

private theorem y1_chk_row425 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 425 5 = true := by decide +kernel

private theorem y1_chk_row430 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 430 5 = true := by decide +kernel

private theorem y1_chk_row435 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 435 5 = true := by decide +kernel

private theorem y1_chk_row440 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 440 5 = true := by decide +kernel

private theorem y1_chk_row445 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 445 5 = true := by decide +kernel

private theorem y1_chk_row450 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 450 5 = true := by decide +kernel

private theorem y1_chk_row455 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 455 5 = true := by decide +kernel

private theorem y1_chk_row460 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 460 5 = true := by decide +kernel

private theorem y1_chk_row465 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 465 5 = true := by decide +kernel

private theorem y1_chk_row470 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 470 5 = true := by decide +kernel

private theorem y1_chk_row475 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 475 5 = true := by decide +kernel

theorem y1_chk_group7 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 420 60 = true :=
  (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 420 30 30 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 420 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 420 5 10 y1_chk_row420 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 425 5 5 y1_chk_row425 y1_chk_row430)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 435 5 10 y1_chk_row435 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 440 5 5 y1_chk_row440 y1_chk_row445))) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 450 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 450 5 10 y1_chk_row450 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 455 5 5 y1_chk_row455 y1_chk_row460)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 465 5 10 y1_chk_row465 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 470 5 5 y1_chk_row470 y1_chk_row475))))

end
end DistinctLinYZ12
