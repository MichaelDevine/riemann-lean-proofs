/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Assembly of `sym_Z4_eq` (`m = 4`) from sharded radix-`2^144` column checks. Apache-2.0. -/
import DistinctBankData_Z4
import DistinctBankPack_Z4_S0
import DistinctBankPack_Z4_S1
import DistinctBankPack_Z4_S2
import DistinctBankPack_Z4_S3
import DistinctBankPack_Z4_S4
import DistinctBankPack_Z4_S5
import DistinctBankPack_Z4_S6
import DistinctBankPack_Z4_S7
import DistinctBankPack_Z4_S8
import DistinctBankPack_Z4_S9
namespace DistinctBankCheck_Z4
open Frontier580 Frontier580Finite5 Frontier580Structural Frontier580Character
open Frontier580ProductHelper DistinctBankHelper DistinctBankData_Z4
open FrontierPriceVB4 (xVec xVec_eq)
open Frontier318Linear (row item)
open FortyBoxArray (read)
open BigOperators

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def colSizesOk : Bool := allCols.all (fun c => Nat.beq c.toList.length 580)
private theorem colSizesOk_thm : colSizesOk = true := by decide +kernel
private theorem xVecLen : Nat.beq xVec.toList.length 580 = true := by decide +kernel

private def boundSum : ℤ := (DistinctData5.z4Blocks).foldl (fun a b => a + blockBound6 b) 0
private def fastBoundSum : ℤ := (DistinctData5.z4Blocks).foldl (fun a b => a + fastBlockBound6 b) 0
private theorem boundSum_eq_fast : boundSum = fastBoundSum := by
  simp only [boundSum, fastBoundSum, blockBound6_eq_fast]
private theorem fastBoundSum_ok : decide (2 * fastBoundSum ≤ (2 : ℤ) ^ 141) = true := by decide +kernel
private theorem boundSum_ok : decide (2 * boundSum ≤ (2 : ℤ) ^ 141) = true := by
  rw [boundSum_eq_fast]; exact fastBoundSum_ok

theorem sym_Z4_symInt :
    (read sym_Z4 : Matrix N4 N4 ℤ) = symInt4 (ints6 4 DistinctData5.z4Blocks) := by
  have hall (j : ℕ) (hj : j < 580) :
      let lr := ((sym_Z4.toList[j]?).getD #[]).toList
      lr.length = 580 ∧ (∀ i < 580, |(lr[i]?).getD 0| ≤ ((2 ^ 141 : ℕ) : ℤ)) ∧
      2 * ((sumColsAux6 allCols).getD j 0) = dotListH lr xVec.toList := by
    have hb : j / 58 < 10 := by omega
    have hthm : runBatch (58 * (j / 58)) 58 = true := by
      interval_cases (j / 58)
      · exact DistinctBankPack_Z4_S0.yzPackB0
      · exact DistinctBankPack_Z4_S1.yzPackB1
      · exact DistinctBankPack_Z4_S2.yzPackB2
      · exact DistinctBankPack_Z4_S3.yzPackB3
      · exact DistinctBankPack_Z4_S4.yzPackB4
      · exact DistinctBankPack_Z4_S5.yzPackB5
      · exact DistinctBankPack_Z4_S6.yzPackB6
      · exact DistinctBankPack_Z4_S7.yzPackB7
      · exact DistinctBankPack_Z4_S8.yzPackB8
      · exact DistinctBankPack_Z4_S9.yzPackB9
    rw [runBatch_eq] at hthm
    have hsp := checkYZSlice6_spec (2 ^ 141) xVec.toList
      (sym_Z4.toList.drop (58 * (j / 58))) ((sumColsAux6 allCols).drop (58 * (j / 58))) 58 (j % 58) hthm (by omega)
    simpa [List.getElem?_drop, getD_drop_zero6, Nat.div_add_mod] using hsp
  apply packT_eq6
  · intro i j; exact icell4_sym_ints6 4 DistinctData5.z4Blocks i j
  · intro i j
    rw [symInt4_ints6, abs_mul, show |(2 : ℤ)| = 2 by norm_num]
    exact two_mul_le6
      (icell4_abs_foldl6 4 (by omega) DistinctData5.z4Blocks izero4 0 i j (by simp [icell4_izero]))
      (of_decide_eq_true boundSum_ok)
  · intro i j
    rw [read_eq_row_colH]
    simpa using (hall i.val i.isLt).2.1 j.val j.isLt
  · intro j
    have hcols : ∀ c ∈ allCols, c.size = 580 := fun c hc => by
      simpa using List.all_eq_true.mp colSizesOk_thm c hc
    have hpackJ : packBank4 xField (ints6 4 DistinctData5.z4Blocks) j = (allCols.map (fun c => item c j.val)).sum := by
      have hbs : blockCols.map Prod.fst = DistinctData5.z4Blocks := rfl
      have hok : AllPackOk6 4 j blockCols := ⟨fun w => DistinctCheckOptZ4_FH_1.blk_opt_FH_1_Z4 w j, ⟨fun w => DistinctCheckOptZ4_FH_2.blk_opt_FH_2_Z4 w j, ⟨fun w => DistinctCheckOptZ4_FH_3.blk_opt_FH_3_Z4 w j, ⟨fun w => DistinctCheckOptZ4_FH_4.blk_opt_FH_4_Z4 w j, ⟨fun w => DistinctCheckOptZ4_FH_5.blk_opt_FH_5_Z4 w j, ⟨fun w => DistinctCheckOptZ4_FH_6.blk_opt_FH_6_Z4 w j, ⟨fun w => DistinctCheckOptZ4_FH_7.blk_opt_FH_7_Z4 w j, ⟨fun w => DistinctCheckOptZ4_FH_8.blk_opt_FH_8_Z4 w j, ⟨fun w => DistinctCheckOptZ4_FH_9.blk_opt_FH_9_Z4 w j, ⟨fun w => DistinctCheckOptZ4_LF3.blk_opt_LF3_Z4 w j, ⟨fun w => DistinctCheckOptZ4_PPT_1.blk_opt_PPT_1_Z4 w j, ⟨fun w => DistinctCheckOptZ4_PPT_2.blk_opt_PPT_2_Z4 w j, ⟨fun w => DistinctCheckOptZ4_PPT_3.blk_opt_PPT_3_Z4 w j, ⟨fun w => DistinctCheckOptZ4_PPT_4.blk_opt_PPT_4_Z4 w j, ⟨fun w => DistinctCheckOptZ4_PPT_5.blk_opt_PPT_5_Z4 w j, ⟨fun w => FrontierCheckVB5_1.blk_VB4_1_Z 4 w j, ⟨fun w => FrontierCheckVB5_2.blk_VB4_2_Z 4 w j, ⟨fun w => FrontierCheckVB5_3.blk_VB4_3_Z 4 w j, ⟨fun w => FrontierCheckVB5_4.blk_VB4_4_Z 4 w j, ⟨fun w => FrontierCheckVB5_5.blk_VB4_5_Z 4 w j, ⟨fun w => DistinctCheckExZ4_LF_0.blk_ex_LF3_all_Z4 w j, ⟨fun w => DistinctCheckExZ4_LF_1.blk_ex_FHLF2_2_Z4 w j, ⟨fun w => DistinctCheckExZ4_LF_2.blk_ex_FHLF2_4_Z4 w j, ⟨fun w => DistinctCheckExZ4_LF_3.blk_ex_FHLF2_6_Z4 w j, ⟨fun w => DistinctCheckExZ4_LF_4.blk_ex_FHLF2_7_Z4 w j, ⟨fun w => DistinctCheckExZ4_LF_5.blk_ex_FHLF2_8_Z4 w j, ⟨fun w => DistinctCheckExZ4_VB.blk_ex_VB4_3_Z4 4 w j, ⟨fun w => DistinctCheckExZ4_VB.blk_ex_VB4_4_Z4 4 w j, ⟨fun w => DistinctCheckExZ4_VB.blk_ex_VB4_5_Z4 4 w j, ⟨fun w => DistinctCheckExZ4_Mix0.blk_ex_PPT_4_Z4 w j, ⟨fun w => DistinctCheckExZ4_Mix1.blk_ex_PPT_6_Z4 w j, ⟨fun w => DistinctCheckExZ4_Mix2.blk_ex_PPT21_3_Z4 w j, ⟨fun w => DistinctCheckExZ4_Mix3.blk_ex_PPT21_5_Z4 w j, ⟨fun w => DistinctCheckExZ4_Mix4.blk_ex_PPT21_7_Z4 w j, ⟨fun w => DistinctCheckExZ4_Mix5.blk_ex_PPT12_4_Z4 w j, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      unfold ints6 allCols
      rw [← hbs, pack_foldl6 4 j blockCols izero4 hok, packBank4_izero, zero_add]
    rw [hpackJ, ← sumColsAux6_getD allCols hcols j.val j.isLt]
    obtain ⟨hlr, _, h2s⟩ := hall j.val j.isLt
    rw [h2s, dotListH_eq_sum _ _ 580 hlr (Nat.beq_eq.mp xVecLen), Finset.sum_range]
    apply Finset.sum_congr rfl; intro i _
    rw [read_eq_row_colH]
    have hxv : (xVec.toList[i.val]?).getD 0 = mon xField (FrontierWords.indexedWord4 i) := by
      simpa [item, Array.getElem?_toList] using xVec_eq i
    rw [hxv]

theorem sym_Z4_eq (i j : N4) :
    (((read sym_Z4 : Matrix N4 N4 ℤ) i j : ℤ) : ℚ) =
      (denomStd5 : ℚ) * symmBank4 (assemble6 uDen5 4 DistinctData5.z4Blocks) i j := by
  rw [sym_Z4_symInt, ← denomStd5_eq]
  exact symInt6_eq (by norm_num [uDen5]) 4 (by omega) DistinctData5.z4Blocks i j

#print axioms sym_Z4_eq
end
end DistinctBankCheck_Z4
