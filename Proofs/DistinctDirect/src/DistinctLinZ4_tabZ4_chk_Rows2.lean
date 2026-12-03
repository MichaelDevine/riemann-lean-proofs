/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` row-wise verification of `tabZ4Dist = 100 * sym_Z4 + scaleFwdToDen5 * (sRFwd + lRFwd)`. Apache-2.0. -/
import DistinctLinZ4_AffineCore
namespace DistinctLinZ4
open Frontier580Finite5 DistinctTrial5 FrontierFwd5Data Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem tabZ4_chk_row120 : affBatch tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 120 5 = true := by decide +kernel

private theorem tabZ4_chk_row125 : affBatch tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 125 5 = true := by decide +kernel

private theorem tabZ4_chk_row130 : affBatch tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 130 5 = true := by decide +kernel

private theorem tabZ4_chk_row135 : affBatch tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 135 5 = true := by decide +kernel

private theorem tabZ4_chk_row140 : affBatch tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 140 5 = true := by decide +kernel

private theorem tabZ4_chk_row145 : affBatch tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 145 5 = true := by decide +kernel

private theorem tabZ4_chk_row150 : affBatch tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 150 5 = true := by decide +kernel

private theorem tabZ4_chk_row155 : affBatch tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 155 5 = true := by decide +kernel

private theorem tabZ4_chk_row160 : affBatch tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 160 5 = true := by decide +kernel

private theorem tabZ4_chk_row165 : affBatch tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 165 5 = true := by decide +kernel

private theorem tabZ4_chk_row170 : affBatch tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 170 5 = true := by decide +kernel

private theorem tabZ4_chk_row175 : affBatch tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 175 5 = true := by decide +kernel

theorem tabZ4_chk_group2 : affBatch tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 120 60 = true :=
  (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 120 30 30 (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 120 15 15 (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 120 5 10 tabZ4_chk_row120 (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 125 5 5 tabZ4_chk_row125 tabZ4_chk_row130)) (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 135 5 10 tabZ4_chk_row135 (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 140 5 5 tabZ4_chk_row140 tabZ4_chk_row145))) (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 150 15 15 (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 150 5 10 tabZ4_chk_row150 (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 155 5 5 tabZ4_chk_row155 tabZ4_chk_row160)) (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 165 5 10 tabZ4_chk_row165 (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 170 5 5 tabZ4_chk_row170 tabZ4_chk_row175))))

end
end DistinctLinZ4
