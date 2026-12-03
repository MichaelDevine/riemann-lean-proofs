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
private theorem z2_chk_row120 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 120 5 = true := by decide +kernel

private theorem z2_chk_row125 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 125 5 = true := by decide +kernel

private theorem z2_chk_row130 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 130 5 = true := by decide +kernel

private theorem z2_chk_row135 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 135 5 = true := by decide +kernel

private theorem z2_chk_row140 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 140 5 = true := by decide +kernel

private theorem z2_chk_row145 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 145 5 = true := by decide +kernel

private theorem z2_chk_row150 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 150 5 = true := by decide +kernel

private theorem z2_chk_row155 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 155 5 = true := by decide +kernel

private theorem z2_chk_row160 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 160 5 = true := by decide +kernel

private theorem z2_chk_row165 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 165 5 = true := by decide +kernel

private theorem z2_chk_row170 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 170 5 = true := by decide +kernel

private theorem z2_chk_row175 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 175 5 = true := by decide +kernel

theorem z2_chk_group2 : affBatch tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 120 60 = true :=
  (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 120 30 30 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 120 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 120 5 10 z2_chk_row120 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 125 5 5 z2_chk_row125 z2_chk_row130)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 135 5 10 z2_chk_row135 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 140 5 5 z2_chk_row140 z2_chk_row145))) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 150 15 15 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 150 5 10 z2_chk_row150 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 155 5 5 z2_chk_row155 z2_chk_row160)) (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 165 5 10 z2_chk_row165 (affBatchJoin tabZ2Dist tabZ5 DistinctBankData_ExZ2.sym_ExZ2 170 5 5 z2_chk_row170 z2_chk_row175))))

end
end DistinctLinYZ12
