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
private theorem y1_chk_row0 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 0 5 = true := by decide +kernel

private theorem y1_chk_row5 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 5 5 = true := by decide +kernel

private theorem y1_chk_row10 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 10 5 = true := by decide +kernel

private theorem y1_chk_row15 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 15 5 = true := by decide +kernel

private theorem y1_chk_row20 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 20 5 = true := by decide +kernel

private theorem y1_chk_row25 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 25 5 = true := by decide +kernel

private theorem y1_chk_row30 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 30 5 = true := by decide +kernel

private theorem y1_chk_row35 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 35 5 = true := by decide +kernel

private theorem y1_chk_row40 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 40 5 = true := by decide +kernel

private theorem y1_chk_row45 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 45 5 = true := by decide +kernel

private theorem y1_chk_row50 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 50 5 = true := by decide +kernel

private theorem y1_chk_row55 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 55 5 = true := by decide +kernel

theorem y1_chk_group0 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 0 60 = true :=
  (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 0 30 30 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 0 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 0 5 10 y1_chk_row0 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 5 5 5 y1_chk_row5 y1_chk_row10)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 15 5 10 y1_chk_row15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 20 5 5 y1_chk_row20 y1_chk_row25))) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 30 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 30 5 10 y1_chk_row30 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 35 5 5 y1_chk_row35 y1_chk_row40)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 45 5 10 y1_chk_row45 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 50 5 5 y1_chk_row50 y1_chk_row55))))

end
end DistinctLinYZ12
