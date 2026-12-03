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
private theorem y1_chk_row120 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 120 5 = true := by decide +kernel

private theorem y1_chk_row125 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 125 5 = true := by decide +kernel

private theorem y1_chk_row130 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 130 5 = true := by decide +kernel

private theorem y1_chk_row135 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 135 5 = true := by decide +kernel

private theorem y1_chk_row140 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 140 5 = true := by decide +kernel

private theorem y1_chk_row145 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 145 5 = true := by decide +kernel

private theorem y1_chk_row150 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 150 5 = true := by decide +kernel

private theorem y1_chk_row155 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 155 5 = true := by decide +kernel

private theorem y1_chk_row160 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 160 5 = true := by decide +kernel

private theorem y1_chk_row165 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 165 5 = true := by decide +kernel

private theorem y1_chk_row170 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 170 5 = true := by decide +kernel

private theorem y1_chk_row175 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 175 5 = true := by decide +kernel

theorem y1_chk_group2 : affBatch tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 120 60 = true :=
  (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 120 30 30 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 120 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 120 5 10 y1_chk_row120 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 125 5 5 y1_chk_row125 y1_chk_row130)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 135 5 10 y1_chk_row135 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 140 5 5 y1_chk_row140 y1_chk_row145))) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 150 15 15 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 150 5 10 y1_chk_row150 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 155 5 5 y1_chk_row155 y1_chk_row160)) (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 165 5 10 y1_chk_row165 (affBatchJoin tabY1Dist tabY5 DistinctBankData_ExY1.sym_ExY1 170 5 5 y1_chk_row170 y1_chk_row175))))

end
end DistinctLinYZ12
