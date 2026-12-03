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
private theorem z2_chk_row420 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 420 5 = true := by decide +kernel

private theorem z2_chk_row425 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 425 5 = true := by decide +kernel

private theorem z2_chk_row430 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 430 5 = true := by decide +kernel

private theorem z2_chk_row435 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 435 5 = true := by decide +kernel

private theorem z2_chk_row440 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 440 5 = true := by decide +kernel

private theorem z2_chk_row445 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 445 5 = true := by decide +kernel

private theorem z2_chk_row450 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 450 5 = true := by decide +kernel

private theorem z2_chk_row455 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 455 5 = true := by decide +kernel

private theorem z2_chk_row460 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 460 5 = true := by decide +kernel

private theorem z2_chk_row465 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 465 5 = true := by decide +kernel

private theorem z2_chk_row470 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 470 5 = true := by decide +kernel

private theorem z2_chk_row475 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 475 5 = true := by decide +kernel

theorem z2_chk_group7 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 420 60 = true :=
  (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 420 30 30 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 420 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 420 5 10 z2_chk_row420 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 425 5 5 z2_chk_row425 z2_chk_row430)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 435 5 10 z2_chk_row435 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 440 5 5 z2_chk_row440 z2_chk_row445))) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 450 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 450 5 10 z2_chk_row450 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 455 5 5 z2_chk_row455 z2_chk_row460)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 465 5 10 z2_chk_row465 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 470 5 5 z2_chk_row470 z2_chk_row475))))

end
end DistinctLinYZ12
