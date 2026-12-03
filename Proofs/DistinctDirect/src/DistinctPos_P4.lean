/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Strict positive-definiteness of `tabP4Dist / denomDist5` via `2^176` integer Cholesky Gram repair. Apache-2.0. -/
import DistinctCholData_P4
import DistinctChol_P4_S0
import DistinctChol_P4_S1
import DistinctChol_P4_S2
import DistinctChol_P4_S3a
import DistinctChol_P4_S3b
import DistinctChol_P4_S4a
import DistinctChol_P4_S4b
import DistinctTrialKMP5
import FrontierDistinctAssembly5
import Frontier318RowSurplus
import Frontier318Symmetry
import DistinctPos_P4_Guards
import DistinctPos_P4_Transpose
import FrontierFwd5DataR
namespace DistinctPos_P4
open Frontier580Finite5 FrontierDistinctAssembly5 Frontier580ProductHelper DistinctTrial5 DistinctCholData_P4
open Frontier318Finite (rationalTable toReal massList rowSurplus guards_of_tests)
open Frontier318Product (All)
open Frontier318Linear (row item)
open FortyBoxArray (read)
open BigOperators

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem pbLen : Nat.beq pb_P4.length 580 = true := by decide +kernel

theorem confirmedGram_P4 :
    (read tabGram_P4 : Matrix W4 W4 ℤ) = (read tabL_P4 : Matrix W4 W4 ℤ) * (read tabLT_P4 : Matrix W4 W4 ℤ) := by
  apply mul_of_pack_and_dot (bits := 206) (bitsA := 97) (bitsB := 97) (bitsC := 193) (Nat.beq_eq.mp pbLen)
  · intro k hk
    have hb : k / 58 < 10 := by omega
    have hthm : runPackBatchH 206 580 97 58 (58 * (k / 58)) tabLT_P4 pb_P4 = true := by
      interval_cases (k / 58)
      · exact DistinctChol_P4_S0.grPackB0
      · exact DistinctChol_P4_S0.grPackB1
      · exact DistinctChol_P4_S1.grPackB2
      · exact DistinctChol_P4_S1.grPackB3
      · exact DistinctChol_P4_S2.grPackB4
      · exact DistinctChol_P4_S2.grPackB5
      · exact DistinctChol_P4_S3a.grPackB6
      · exact DistinctChol_P4_S3b.grPackB7
      · exact DistinctChol_P4_S4a.grPackB8
      · exact DistinctChol_P4_S4b.grPackB9
    rw [runPackBatchH_eq] at hthm
    have hsp := checkPackSliceH_spec (Int.ofNat (2 ^ 206)) 580 (2 ^ 97)
      (tabLT_P4.toList.drop (58 * (k / 58))) (pb_P4.drop (58 * (k / 58))) 58 (k % 58) hthm (by omega)
    simp only [List.getElem?_drop, show 58 * (k / 58) + k % 58 = k from Nat.div_add_mod k 58] at hsp
    exact hsp
  · intro i hi
    have hb : i / 58 < 10 := by omega
    have hthm : runDotBatchH 206 580 580 97 193 58 (58 * (i / 58)) pb_P4 tabL_P4 tabGram_P4 = true := by
      interval_cases (i / 58)
      · exact DistinctChol_P4_S0.grDotB0
      · exact DistinctChol_P4_S0.grDotB1
      · exact DistinctChol_P4_S1.grDotB2
      · exact DistinctChol_P4_S1.grDotB3
      · exact DistinctChol_P4_S2.grDotB4
      · exact DistinctChol_P4_S2.grDotB5
      · exact DistinctChol_P4_S3a.grDotB6
      · exact DistinctChol_P4_S3b.grDotB7
      · exact DistinctChol_P4_S4a.grDotB8
      · exact DistinctChol_P4_S4b.grDotB9
    rw [runDotBatchH_eq] at hthm
    have hsp := checkDotSliceH_spec (Int.ofNat (2 ^ 206)) 580 580 (2 ^ 97) (2 ^ 193) pb_P4
      (tabL_P4.toList.drop (58 * (i / 58))) (tabGram_P4.toList.drop (58 * (i / 58))) 58 (i % 58) hthm (by omega)
    simp only [List.getElem?_drop, show 58 * (i / 58) + i % 58 = i from Nat.div_add_mod i 58] at hsp
    exact hsp
  · norm_num
  · norm_num
  · omega

private theorem all_of_lt {p : ℕ → Prop} : ∀ n, (∀ i < n, p i) → All p n
  | 0, _ => trivial
  | n + 1, h => ⟨all_of_lt n (fun i hi => h i (by omega)), h n (by omega)⟩

theorem tabP4Dist_posDef : (toReal (rationalTable (read tabP4Dist : Matrix W4 W4 ℤ) denomDist5)).PosDef := by
  have hlt : (read tabLT_P4 : Matrix (Fin 580) (Fin 580) ℤ) = (read tabL_P4 : Matrix (Fin 580) (Fin 580) ℤ).transpose := by
    have hr : ∀ r ∈ tabL_P4.toList, r.size = 580 := fun r hr => by simpa using List.all_eq_true.mp DistinctPos_P4_Checks.lRect r hr
    exact read_transpose_of_listsH tabL_P4 tabLT_P4 580 580 hr (eqMatIntH_eq DistinctPos_P4_Checks.lTransB)
  have hprod : (read tabGram_P4 : Matrix (Fin 580) (Fin 580) ℤ) =
      (read tabL_P4 : Matrix (Fin 580) (Fin 580) ℤ) * (read tabL_P4 : Matrix (Fin 580) (Fin 580) ℤ).transpose := by
    rw [← hlt]; exact confirmedGram_P4
  have hasym : (read tabP4Dist : Matrix (Fin 580) (Fin 580) ℤ).transpose = (read tabP4Dist : Matrix (Fin 580) (Fin 580) ℤ) := by
    have hr : ∀ r ∈ tabP4Dist.toList, r.size = 580 := fun r hr => by simpa using List.all_eq_true.mp DistinctPos_P4_Checks.aRect r hr
    exact (read_transpose_of_listsH tabP4Dist tabP4Dist 580 580 hr (eqMatIntH_eq DistinctPos_P4_Checks.aSymB)).symm
  have hsym : (toReal (rationalTable (read tabP4Dist : Matrix (Fin 580) (Fin 580) ℤ) denomDist5)).IsHermitian := by
    change (toReal (rationalTable (read tabP4Dist : Matrix (Fin 580) (Fin 580) ℤ) denomDist5)).conjTranspose = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [toReal, rationalTable, Matrix.transpose_apply]
    have hij := congrFun (congrFun hasym i) j
    simp only [Matrix.transpose_apply] at hij
    rw [hij]
  have hok := DistinctPos_P4_Checks.guardsFastOk
  unfold FrontierFwd5CholPR_S5.guardBatch at hok
  rw [forceIntH_eq, forceIntH_eq] at hok
  have hguards : All (fun i => rowSurplus tabP4Dist tabGram_P4 (2 ^ 176) denomDist5 580 i = true) 580 := by
    refine all_of_lt 580 (fun i hi => ?_)
    have hs := FrontierFwd5CholPR_S5.surplusRows_sound (Int.ofNat (2 ^ 176)) denomDist5 580 0 tabP4Dist.toList tabGram_P4.toList 580 i hok hi
    have hrow1 : tabP4Dist.toList.getD i #[] = row tabP4Dist i := by simp [row, List.getD_eq_getElem?_getD]
    have hrow2 : tabGram_P4.toList.getD i #[] = row tabGram_P4 i := by simp [row, List.getD_eq_getElem?_getD]
    rw [Nat.zero_add, hrow1, hrow2, show (Int.ofNat (2 ^ 176) : ℤ) = (2 : ℤ) ^ 176 by norm_num] at hs
    unfold rowSurplus
    exact decide_eq_true hs
  exact FrontierFwd5Data.integer_gram_repair_n (read tabP4Dist : Matrix (Fin 580) (Fin 580) ℤ) (read tabL_P4) (read tabGram_P4) (2 ^ 176) denomDist5
    (by norm_num) (by rw [FrontierDistinctAssembly5.denomDist5_val]; norm_num) hsym hprod
    (guards_of_tests tabP4Dist tabGram_P4 (2 ^ 176) denomDist5 hguards)

#print axioms tabP4Dist_posDef
end
end DistinctPos_P4
