/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Assembly of `sym_ExZ2_eq` (`m = 2`) from sharded radix-`2^144` column checks. Apache-2.0. -/
import DistinctBankData_ExZ2
import DistinctBankPack_ExZ2_S0
import DistinctBankPack_ExZ2_S1
namespace DistinctBankCheck_ExZ2
open Frontier580 Frontier580Finite5 Frontier580Structural Frontier580Character
open Frontier580ProductHelper DistinctBankHelper DistinctBankData_ExZ2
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

private def boundSum : ℤ := (DistinctData5.extraZ2Blocks).foldl (fun a b => a + blockBound6 b) 0
private def fastBoundSum : ℤ := (DistinctData5.extraZ2Blocks).foldl (fun a b => a + fastBlockBound6 b) 0
private theorem boundSum_eq_fast : boundSum = fastBoundSum := by
  simp only [boundSum, fastBoundSum, blockBound6_eq_fast]
private theorem fastBoundSum_ok : decide (2 * fastBoundSum ≤ (2 : ℤ) ^ 141) = true := by decide +kernel
private theorem boundSum_ok : decide (2 * boundSum ≤ (2 : ℤ) ^ 141) = true := by
  rw [boundSum_eq_fast]; exact fastBoundSum_ok

theorem sym_ExZ2_symInt :
    (read sym_ExZ2 : Matrix N4 N4 ℤ) = symInt4 (ints6 2 DistinctData5.extraZ2Blocks) := by
  have hall (j : ℕ) (hj : j < 580) :
      let lr := ((sym_ExZ2.toList[j]?).getD #[]).toList
      lr.length = 580 ∧ (∀ i < 580, |(lr[i]?).getD 0| ≤ ((2 ^ 141 : ℕ) : ℤ)) ∧
      2 * ((sumColsAux6 allCols).getD j 0) = dotListH lr xVec.toList := by
    have hb : j / 58 < 10 := by omega
    have hthm : runBatch (58 * (j / 58)) 58 = true := by
      interval_cases (j / 58)
      · exact DistinctBankPack_ExZ2_S0.yzPackB0
      · exact DistinctBankPack_ExZ2_S0.yzPackB1
      · exact DistinctBankPack_ExZ2_S0.yzPackB2
      · exact DistinctBankPack_ExZ2_S0.yzPackB3
      · exact DistinctBankPack_ExZ2_S0.yzPackB4
      · exact DistinctBankPack_ExZ2_S1.yzPackB5
      · exact DistinctBankPack_ExZ2_S1.yzPackB6
      · exact DistinctBankPack_ExZ2_S1.yzPackB7
      · exact DistinctBankPack_ExZ2_S1.yzPackB8
      · exact DistinctBankPack_ExZ2_S1.yzPackB9
    rw [runBatch_eq] at hthm
    have hsp := checkYZSlice6_spec (2 ^ 141) xVec.toList
      (sym_ExZ2.toList.drop (58 * (j / 58))) ((sumColsAux6 allCols).drop (58 * (j / 58))) 58 (j % 58) hthm (by omega)
    simpa [List.getElem?_drop, getD_drop_zero6, Nat.div_add_mod] using hsp
  apply packT_eq6
  · intro i j; exact icell4_sym_ints6 2 DistinctData5.extraZ2Blocks i j
  · intro i j
    rw [symInt4_ints6, abs_mul, show |(2 : ℤ)| = 2 by norm_num]
    exact two_mul_le6
      (icell4_abs_foldl6 2 (by omega) DistinctData5.extraZ2Blocks izero4 0 i j (by simp [icell4_izero]))
      (of_decide_eq_true boundSum_ok)
  · intro i j
    rw [read_eq_row_colH]
    simpa using (hall i.val i.isLt).2.1 j.val j.isLt
  · intro j
    have hcols : ∀ c ∈ allCols, c.size = 580 := fun c hc => by
      simpa using List.all_eq_true.mp colSizesOk_thm c hc
    have hpackJ : packBank4 xField (ints6 2 DistinctData5.extraZ2Blocks) j = (allCols.map (fun c => item c j.val)).sum := by
      have hbs : blockCols.map Prod.fst = DistinctData5.extraZ2Blocks := rfl
      have hok : AllPackOk6 2 j blockCols := ⟨fun w => DistinctCheckExZ2_0.blk_Z2_PPT21_3 w j, ⟨fun w => DistinctCheckExZ2_1.blk_Z2_PPT21_5 w j, ⟨fun w => DistinctCheckExZ2_2.blk_Z2_PPT21_7 w j, ⟨fun w => DistinctCheckExZ2_3.blk_Z2_PPT12_2 w j, ⟨fun w => DistinctCheckExZ2_4.blk_Z2_PPT12_4 w j, ⟨fun w => DistinctCheckExZ2_5.blk_Z2_PPT12_6 w j, trivial⟩⟩⟩⟩⟩⟩
      unfold ints6 allCols
      rw [← hbs, pack_foldl6 2 j blockCols izero4 hok, packBank4_izero, zero_add]
    rw [hpackJ, ← sumColsAux6_getD allCols hcols j.val j.isLt]
    obtain ⟨hlr, _, h2s⟩ := hall j.val j.isLt
    rw [h2s, dotListH_eq_sum _ _ 580 hlr (Nat.beq_eq.mp xVecLen), Finset.sum_range]
    apply Finset.sum_congr rfl; intro i _
    rw [read_eq_row_colH]
    have hxv : (xVec.toList[i.val]?).getD 0 = mon xField (FrontierWords.indexedWord4 i) := by
      simpa [item, Array.getElem?_toList] using xVec_eq i
    rw [hxv]

theorem sym_ExZ2_eq (i j : N4) :
    (((read sym_ExZ2 : Matrix N4 N4 ℤ) i j : ℤ) : ℚ) =
      (denomStd5 : ℚ) * symmBank4 (assemble6 uDen5 2 DistinctData5.extraZ2Blocks) i j := by
  rw [sym_ExZ2_symInt, ← denomStd5_eq]
  exact symInt6_eq (by norm_num [uDen5]) 2 (by omega) DistinctData5.extraZ2Blocks i j

#print axioms sym_ExZ2_eq
end
end DistinctBankCheck_ExZ2
