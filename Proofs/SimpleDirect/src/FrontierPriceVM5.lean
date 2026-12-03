/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Assembly of `vT146_eq`, `tabVM5_eq`, and `tabVMV5_eq` (`W = 580, K' = 146`). -/
import FrontierPriceVM5Data
import FrontierPriceVM5TransposeTiles
import FrontierPriceVM5_P0
import FrontierPriceVM5_P1
import FrontierPriceVM5_P2
import FrontierPriceVM5_P3
import FrontierPriceVM5_P4
import FrontierPriceVM5_D0
import FrontierPriceVM5_D1
import FrontierPriceVM5_D2
namespace FrontierPriceVM5
open Frontier580Finite5 Frontier580ProductHelper FrontierPriceTrial5
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem vT146_eq : (read vT146 : Matrix W4 K146 ℤ) = (read Frontier580Data5.vInt146 : Matrix K146 W4 ℤ).transpose :=
  FrontierPriceVM5Tiles.vm_trans

theorem tabVM5_eq :
    (read tabVM5 : Matrix K146 W4 ℤ) =
      (read Frontier580Data5.vInt146 : Matrix K146 W4 ℤ) * (read tabM5 : Matrix W4 W4 ℤ) := by
  apply mul_of_pack_and_dot (bits := 224) (bitsA := 85) (bitsB := 126) (bitsC := 192) (Nat.beq_eq.mp FrontierPriceVM5_P0.pbM5Len)
  · intro k hk
    have hb : k / 58 < 10 := by omega
    have hthm : runPackBatchH 224 580 126 58 (58 * (k / 58)) tabM5 pbM5 = true := by
      interval_cases (k / 58)
      · exact FrontierPriceVM5_P0.vmPackMB0
      · exact FrontierPriceVM5_P0.vmPackMB1
      · exact FrontierPriceVM5_P1.vmPackMB2
      · exact FrontierPriceVM5_P1.vmPackMB3
      · exact FrontierPriceVM5_P2.vmPackMB4
      · exact FrontierPriceVM5_P2.vmPackMB5
      · exact FrontierPriceVM5_P3.vmPackMB6
      · exact FrontierPriceVM5_P3.vmPackMB7
      · exact FrontierPriceVM5_P4.vmPackMB8
      · exact FrontierPriceVM5_P4.vmPackMB9
    rw [runPackBatchH_eq] at hthm
    have hsp := checkPackSliceH_spec (Int.ofNat (2 ^ 224)) 580 (2 ^ 126)
      (tabM5.toList.drop (58 * (k / 58))) (pbM5.drop (58 * (k / 58))) 58 (k % 58) hthm (by omega)
    simp only [List.getElem?_drop, show 58 * (k / 58) + k % 58 = k from Nat.div_add_mod k 58] at hsp
    exact hsp
  · intro i hi
    have hb : i / 50 < 3 := by omega
    have hthm : runDotBatchH 224 580 580 85 192 (min 50 (146 - 50 * (i / 50))) (50 * (i / 50)) pbM5 Frontier580Data5.vInt146 tabVM5 = true := by
      interval_cases (i / 50)
      · exact FrontierPriceVM5_D0.vmDotB0
      · exact FrontierPriceVM5_D1.vmDotB1
      · exact FrontierPriceVM5_D2.vmDotB2
    rw [runDotBatchH_eq] at hthm
    have hsp := checkDotSliceH_spec (Int.ofNat (2 ^ 224)) 580 580 (2 ^ 85) (2 ^ 192) pbM5
      (Frontier580Data5.vInt146.toList.drop (50 * (i / 50))) (tabVM5.toList.drop (50 * (i / 50)))
      (min 50 (146 - 50 * (i / 50))) (i % 50) hthm (by omega)
    simp only [List.getElem?_drop, show 50 * (i / 50) + i % 50 = i from Nat.div_add_mod i 50] at hsp
    exact hsp
  · norm_num
  · norm_num
  · omega

set_option exponentiation.threshold 512 in
theorem tabVMV5_eq :
    (read tabVMV5 : Matrix K146 K146 ℤ) =
      (read Frontier580Data5.vInt146 : Matrix K146 W4 ℤ) * (read tabM5 : Matrix W4 W4 ℤ) *
      (read Frontier580Data5.vInt146 : Matrix K146 W4 ℤ).transpose := by
  rw [← tabVM5_eq, ← vT146_eq]
  apply mul_of_pack_and_dot (bits := 292) (bitsA := 192) (bitsB := 85) (bitsC := 272) (Nat.beq_eq.mp FrontierPriceVM5_P0.pbVT5Len)
  · intro k hk
    have hb : k / 58 < 10 := by omega
    have hthm : runPackBatchH 292 146 85 58 (58 * (k / 58)) vT146 pbVT5 = true := by
      interval_cases (k / 58)
      · exact FrontierPriceVM5_P0.vmPackVB0
      · exact FrontierPriceVM5_P0.vmPackVB1
      · exact FrontierPriceVM5_P1.vmPackVB2
      · exact FrontierPriceVM5_P1.vmPackVB3
      · exact FrontierPriceVM5_P2.vmPackVB4
      · exact FrontierPriceVM5_P2.vmPackVB5
      · exact FrontierPriceVM5_P3.vmPackVB6
      · exact FrontierPriceVM5_P3.vmPackVB7
      · exact FrontierPriceVM5_P4.vmPackVB8
      · exact FrontierPriceVM5_P4.vmPackVB9
    rw [runPackBatchH_eq] at hthm
    have hsp := checkPackSliceH_spec (Int.ofNat (2 ^ 292)) 146 (2 ^ 85)
      (vT146.toList.drop (58 * (k / 58))) (pbVT5.drop (58 * (k / 58))) 58 (k % 58) hthm (by omega)
    simp only [List.getElem?_drop, show 58 * (k / 58) + k % 58 = k from Nat.div_add_mod k 58] at hsp
    exact hsp
  · intro i hi
    have hb : i / 50 < 3 := by omega
    have hthm : runDotBatchH 292 580 146 192 272 (min 50 (146 - 50 * (i / 50))) (50 * (i / 50)) pbVT5 tabVM5 tabVMV5 = true := by
      interval_cases (i / 50)
      · exact FrontierPriceVM5_D0.vmvDotB0
      · exact FrontierPriceVM5_D1.vmvDotB1
      · exact FrontierPriceVM5_D2.vmvDotB2
    rw [runDotBatchH_eq] at hthm
    have hsp := checkDotSliceH_spec (Int.ofNat (2 ^ 292)) 580 146 (2 ^ 192) (2 ^ 272) pbVT5
      (tabVM5.toList.drop (50 * (i / 50))) (tabVMV5.toList.drop (50 * (i / 50)))
      (min 50 (146 - 50 * (i / 50))) (i % 50) hthm (by omega)
    simp only [List.getElem?_drop, show 50 * (i / 50) + i % 50 = i from Nat.div_add_mod i 50] at hsp
    exact hsp
  · norm_num
  · norm_num
  · omega

#print axioms tabVM5_eq
#print axioms tabVMV5_eq
end
end FrontierPriceVM5
