/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Assembly of `tabVM1Dist_eq` and `tabVMV1Dist_eq`. Apache-2.0. -/
import DistinctVM1Data
import DistinctTrialKMP5
import DistinctVM1Pack_S0
import DistinctVM1Pack_S1
import DistinctVM1Pack_S2
import DistinctVM1Pack_S3
import DistinctVM1Pack_S4
import DistinctVM1Dot_S0
import DistinctVM1Dot_S1
import DistinctVM1Dot_S2
namespace DistinctPriceVM1
open Frontier580Finite5 Frontier580ProductHelper DistinctTrial5 DistinctVM1Data FrontierPriceVM5
open FortyBoxArray (read)

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pbM1Len : Nat.beq pbM1.length 580 = true := by decide +kernel
private theorem pbVT1Len : Nat.beq pbVT1.length 580 = true := by decide +kernel

theorem tabVM1Dist_eq :
    (read tabVM1Dist : Matrix K146 W4 ℤ) =
      (read Frontier580Data5.vInt146 : Matrix K146 W4 ℤ) * (read tabM1Dist : Matrix W4 W4 ℤ) := by
  apply mul_of_pack_and_dot (bits := 221) (bitsA := 84) (bitsB := 125) (bitsC := 191) (Nat.beq_eq.mp pbM1Len)
  · intro k hk
    have hb : k / 58 < 10 := by omega
    have hthm : runPackBatchH 221 580 125 58 (58 * (k / 58)) tabM1Dist pbM1 = true := by
      interval_cases (k / 58)
      · exact DistinctVM1Pack_S0.vmPackMB0
      · exact DistinctVM1Pack_S0.vmPackMB1
      · exact DistinctVM1Pack_S1.vmPackMB2
      · exact DistinctVM1Pack_S1.vmPackMB3
      · exact DistinctVM1Pack_S2.vmPackMB4
      · exact DistinctVM1Pack_S2.vmPackMB5
      · exact DistinctVM1Pack_S3.vmPackMB6
      · exact DistinctVM1Pack_S3.vmPackMB7
      · exact DistinctVM1Pack_S4.vmPackMB8
      · exact DistinctVM1Pack_S4.vmPackMB9
    rw [runPackBatchH_eq] at hthm
    have hsp := checkPackSliceH_spec (Int.ofNat (2 ^ 221)) 580 (2 ^ 125)
      (tabM1Dist.toList.drop (58 * (k / 58))) (pbM1.drop (58 * (k / 58))) 58 (k % 58) hthm (by omega)
    simp only [List.getElem?_drop, show 58 * (k / 58) + k % 58 = k from Nat.div_add_mod k 58] at hsp
    exact hsp
  · intro i hi
    have hb : i / 50 < 3 := by omega
    have hthm : runDotBatchH 221 580 580 84 191 (min 50 (146 - 50 * (i / 50))) (50 * (i / 50)) pbM1 Frontier580Data5.vInt146 tabVM1Dist = true := by
      interval_cases (i / 50)
      · exact DistinctVM1Dot_S0.vmDotB0
      · exact DistinctVM1Dot_S1.vmDotB1
      · exact DistinctVM1Dot_S2.vmDotB2
    rw [runDotBatchH_eq] at hthm
    have hsp := checkDotSliceH_spec (Int.ofNat (2 ^ 221)) 580 580 (2 ^ 84) (2 ^ 191) pbM1
      (Frontier580Data5.vInt146.toList.drop (50 * (i / 50))) (tabVM1Dist.toList.drop (50 * (i / 50)))
      (min 50 (146 - 50 * (i / 50))) (i % 50) hthm (by omega)
    simp only [List.getElem?_drop, show 50 * (i / 50) + i % 50 = i from Nat.div_add_mod i 50] at hsp
    exact hsp
  · norm_num
  · norm_num
  · omega

set_option exponentiation.threshold 512 in
theorem tabVMV1Dist_eq :
    (read tabVMV1Dist : Matrix K146 K146 ℤ) =
      (read Frontier580Data5.vInt146 : Matrix K146 W4 ℤ) * (read tabM1Dist : Matrix W4 W4 ℤ) *
      (read Frontier580Data5.vInt146 : Matrix K146 W4 ℤ).transpose := by
  rw [← tabVM1Dist_eq, ← FrontierPriceVM5.vT146_eq]
  apply mul_of_pack_and_dot (bits := 287) (bitsA := 191) (bitsB := 84) (bitsC := 269) (Nat.beq_eq.mp pbVT1Len)
  · intro k hk
    have hb : k / 58 < 10 := by omega
    have hthm : runPackBatchH 287 146 84 58 (58 * (k / 58)) vT146 pbVT1 = true := by
      interval_cases (k / 58)
      · exact DistinctVM1Pack_S0.vmPackVB0
      · exact DistinctVM1Pack_S0.vmPackVB1
      · exact DistinctVM1Pack_S1.vmPackVB2
      · exact DistinctVM1Pack_S1.vmPackVB3
      · exact DistinctVM1Pack_S2.vmPackVB4
      · exact DistinctVM1Pack_S2.vmPackVB5
      · exact DistinctVM1Pack_S3.vmPackVB6
      · exact DistinctVM1Pack_S3.vmPackVB7
      · exact DistinctVM1Pack_S4.vmPackVB8
      · exact DistinctVM1Pack_S4.vmPackVB9
    rw [runPackBatchH_eq] at hthm
    have hsp := checkPackSliceH_spec (Int.ofNat (2 ^ 287)) 146 (2 ^ 84)
      (vT146.toList.drop (58 * (k / 58))) (pbVT1.drop (58 * (k / 58))) 58 (k % 58) hthm (by omega)
    simp only [List.getElem?_drop, show 58 * (k / 58) + k % 58 = k from Nat.div_add_mod k 58] at hsp
    exact hsp
  · intro i hi
    have hb : i / 50 < 3 := by omega
    have hthm : runDotBatchH 287 580 146 191 269 (min 50 (146 - 50 * (i / 50))) (50 * (i / 50)) pbVT1 tabVM1Dist tabVMV1Dist = true := by
      interval_cases (i / 50)
      · exact DistinctVM1Dot_S0.vmvDotB0
      · exact DistinctVM1Dot_S1.vmvDotB1
      · exact DistinctVM1Dot_S2.vmvDotB2
    rw [runDotBatchH_eq] at hthm
    have hsp := checkDotSliceH_spec (Int.ofNat (2 ^ 287)) 580 146 (2 ^ 191) (2 ^ 269) pbVT1
      (tabVM1Dist.toList.drop (50 * (i / 50))) (tabVMV1Dist.toList.drop (50 * (i / 50)))
      (min 50 (146 - 50 * (i / 50))) (i % 50) hthm (by omega)
    simp only [List.getElem?_drop, show 50 * (i / 50) + i % 50 = i from Nat.div_add_mod i 50] at hsp
    exact hsp
  · norm_num
  · norm_num
  · omega
end
end DistinctPriceVM1
