/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   `O(N^2)` row-wise verification of `tabZ4Dist = 100 * sym_Z4 + scaleFwdToDen5 * (sRFwd + lRFwd)`. Apache-2.0. -/
import DistinctLinZ4_tabZ4_chk_Rows0
import DistinctLinZ4_tabZ4_chk_Rows1
import DistinctLinZ4_tabZ4_chk_Rows2
import DistinctLinZ4_tabZ4_chk_Rows3
import DistinctLinZ4_tabZ4_chk_Rows4
import DistinctLinZ4_tabZ4_chk_Rows5
import DistinctLinZ4_tabZ4_chk_Rows6
import DistinctLinZ4_tabZ4_chk_Rows7
import DistinctLinZ4_tabZ4_chk_Rows8
import DistinctLinZ4_tabZ4_chk_Rows9
namespace DistinctLinZ4
open Frontier580Finite5 DistinctTrial5 FrontierFwd5Data Frontier580ProductHelper
open Frontier318Linear (row item)
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem tabZ4_chk : checkZRows tabZ4Dist.toList DistinctBankData_Z4.sym_Z4.toList sRFwd.toList lRFwd.toList 580 = true :=
  (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 0 300 280 (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 0 120 180 (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 0 60 60 tabZ4_chk_group0 tabZ4_chk_group1) (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 120 60 120 tabZ4_chk_group2 (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 180 60 60 tabZ4_chk_group3 tabZ4_chk_group4))) (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 300 120 160 (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 300 60 60 tabZ4_chk_group5 tabZ4_chk_group6) (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 420 60 100 tabZ4_chk_group7 (affBatchJoin tabZ4Dist DistinctBankData_Z4.sym_Z4 sRFwd lRFwd 480 60 40 tabZ4_chk_group8 tabZ4_chk_group9))))


theorem tabZ4Dist_eq (i j : W4) :
    (read tabZ4Dist : Matrix W4 W4 ℤ) i j =
      100 * (read DistinctBankData_Z4.sym_Z4 : Matrix W4 W4 ℤ) i j +
      scaleFwdToDen5 * ((read sRFwd : Matrix W4 W4 ℤ) i j + (read lRFwd : Matrix W4 W4 ℤ) i j) := by
  obtain ⟨h1, h2, h3, heq⟩ :=
    checkZRows_get tabZ4Dist.toList DistinctBankData_Z4.sym_Z4.toList sRFwd.toList lRFwd.toList 580 i.val tabZ4_chk i.isLt
  have hget (m : FortyBoxArray.Rows) : (read m : Matrix W4 W4 ℤ) i j = ((m.toList[i.val]?).getD #[]).toList.getD j.val 0 := by
    change item (row m i.val) j.val = _
    simp [row, item, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  simp only [hget]
  rw [heq, combZRow_getD _ _ _ j.val (by rw [h1]; exact j.isLt) (by rw [h2]; exact j.isLt) (by rw [h3]; exact j.isLt)]
end
end DistinctLinZ4
