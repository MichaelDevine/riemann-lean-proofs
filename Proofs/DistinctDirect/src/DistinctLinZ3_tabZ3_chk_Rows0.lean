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
private theorem tabZ3_chk_row0 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 0 5 = true := by decide +kernel

private theorem tabZ3_chk_row5 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 5 5 = true := by decide +kernel

private theorem tabZ3_chk_row10 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 10 5 = true := by decide +kernel

private theorem tabZ3_chk_row15 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 15 5 = true := by decide +kernel

private theorem tabZ3_chk_row20 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 20 5 = true := by decide +kernel

private theorem tabZ3_chk_row25 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 25 5 = true := by decide +kernel

private theorem tabZ3_chk_row30 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 30 5 = true := by decide +kernel

private theorem tabZ3_chk_row35 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 35 5 = true := by decide +kernel

private theorem tabZ3_chk_row40 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 40 5 = true := by decide +kernel

private theorem tabZ3_chk_row45 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 45 5 = true := by decide +kernel

private theorem tabZ3_chk_row50 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 50 5 = true := by decide +kernel

private theorem tabZ3_chk_row55 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 55 5 = true := by decide +kernel

theorem tabZ3_chk_group0 : affBatch tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 0 60 = true :=
  (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 0 30 30 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 0 15 15 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 0 5 10 tabZ3_chk_row0 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 5 5 5 tabZ3_chk_row5 tabZ3_chk_row10)) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 15 5 10 tabZ3_chk_row15 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 20 5 5 tabZ3_chk_row20 tabZ3_chk_row25))) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 30 15 15 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 30 5 10 tabZ3_chk_row30 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 35 5 5 tabZ3_chk_row35 tabZ3_chk_row40)) (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 45 5 10 tabZ3_chk_row45 (affBatchJoin tabZ3Dist DistinctBankData_Z3.sym_Z3 sRFwd lRFwd 50 5 5 tabZ3_chk_row50 tabZ3_chk_row55))))

end
end DistinctLinZ3
