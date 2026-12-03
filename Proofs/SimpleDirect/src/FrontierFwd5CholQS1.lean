/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Exact `2^118` integer Cholesky + Gershgorin row-surplus assembly (`FrontierFwd5CholQS1`). -/
import FrontierFwd5CholQS1Data
import FrontierFwd5CholQS1_S0
import FrontierFwd5CholQS1_S1
import FrontierFwd5CholQS1_S2
import FrontierFwd5CholQS1_S3
import FrontierFwd5CholQS1_S4
import FrontierFwd5CholQS1_S5
import Frontier318RowSurplus
import Frontier318Symmetry
namespace FrontierFwd5CholQS1
open Frontier580 Frontier580Finite5 FrontierFwd5Data FrontierPriceFwd5
open Frontier580ProductHelper
open Frontier318Finite (rationalTable toReal massList rowSurplus guards_of_tests)
open Frontier318Product (All)
open Frontier318Linear (row item)
open FortyBoxArray (read)
open BigOperators

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem slice_pack {start len k : ℕ}
    (hok : runPackBatchH 148 579 68 len start tabLT pbList = true)
    (hlo : start ≤ k) (hhi : k < start + len) :
    let lb := ((tabLT.toList[k]?).getD #[]).toList
    lb.length = 579 ∧ (∀ j < 579, |(lb[j]?).getD 0| ≤ ((2 ^ 68 : ℕ) : ℤ)) ∧
    (pbList[k]?).getD 0 = Frontier318Product.codeList (Int.ofNat (2 ^ 148)) lb := by
  rw [runPackBatchH_eq] at hok
  have hsp := checkPackSliceH_spec (Int.ofNat (2 ^ 148)) 579 (2 ^ 68)
    (tabLT.toList.drop start) (pbList.drop start) len (k - start) hok (by omega)
  simpa [List.getElem?_drop, show start + (k - start) = k by omega] using hsp

private theorem slice_dot {start len i : ℕ}
    (hok : runDotBatchH 148 579 579 68 138 len start pbList tabL tabG = true)
    (hlo : start ≤ i) (hhi : i < start + len) :
    let la := ((tabL.toList[i]?).getD #[]).toList
    let lc := ((tabG.toList[i]?).getD #[]).toList
    la.length = 579 ∧ (∀ k < 579, |(la[k]?).getD 0| ≤ ((2 ^ 68 : ℕ) : ℤ)) ∧
    lc.length = 579 ∧ (∀ j < 579, |(lc[j]?).getD 0| ≤ ((2 ^ 138 : ℕ) : ℤ)) ∧
    Frontier318Product.codeList (Int.ofNat (2 ^ 148)) lc = dotListH la pbList := by
  rw [runDotBatchH_eq] at hok
  have hsp := checkDotSliceH_spec (Int.ofNat (2 ^ 148)) 579 579 (2 ^ 68) (2 ^ 138) pbList
    (tabL.toList.drop start) (tabG.toList.drop start) len (i - start) hok (by omega)
  simpa [List.getElem?_drop, show start + (i - start) = i by omega] using hsp

theorem gram_eq :
    (read tabG : Matrix (Fin 579) (Fin 579) ℤ) =
      (read tabL : Matrix (Fin 579) (Fin 579) ℤ) * (read tabLT : Matrix (Fin 579) (Fin 579) ℤ) := by
  apply mul_of_pack_and_dot (bits := 148) (bitsA := 68) (bitsB := 68) (bitsC := 138) (Nat.beq_eq.mp FrontierFwd5CholQS1_S0.pbLen)
  · intro k hk
    by_cases h1 : k < 116
    · exact slice_pack (k := k) FrontierFwd5CholQS1_S0.packS0 (Nat.zero_le k) h1
    · by_cases h2 : k < 232
      · exact slice_pack (k := k) FrontierFwd5CholQS1_S1.packS1 (by omega) h2
      · by_cases h3 : k < 348
        · exact slice_pack (k := k) FrontierFwd5CholQS1_S2.packS2 (by omega) h3
        · by_cases h4 : k < 464
          · exact slice_pack (k := k) FrontierFwd5CholQS1_S3.packS3 (by omega) h4
          · exact slice_pack (k := k) FrontierFwd5CholQS1_S4.packS4 (by omega) (by omega)
  · intro i hi
    by_cases h1 : i < 232
    · exact slice_dot (i := i) FrontierFwd5CholQS1_S0.dotS0 (Nat.zero_le i) h1
    · by_cases h2 : i < 330
      · exact slice_dot (i := i) FrontierFwd5CholQS1_S1.dotS1 (by omega) h2
      · by_cases h3 : i < 405
        · exact slice_dot (i := i) FrontierFwd5CholQS1_S2.dotS2 (by omega) h3
        · by_cases h4 : i < 470
          · exact slice_dot (i := i) FrontierFwd5CholQS1_S3.dotS3 (by omega) h4
          · by_cases h5 : i < 528
            · exact slice_dot (i := i) FrontierFwd5CholQS1_S4.dotS4 (by omega) h5
            · exact slice_dot (i := i) FrontierFwd5CholQS1_S5.dotS5 (by omega) (by omega)
  · norm_num
  · norm_num
  · omega

private theorem all_of_lt {p : ℕ → Prop} : ∀ m, (∀ i < m, p i) → All p m
  | 0, _ => trivial
  | m + 1, h => ⟨all_of_lt m (fun i hi => h i (by omega)), h m (by omega)⟩

theorem tab_posDef : (toReal (rationalTable (read qS1Fwd : Matrix (Fin 579) (Fin 579) ℤ) dFwd5)).PosDef := by
  have hlt : (read tabLT : Matrix (Fin 579) (Fin 579) ℤ) = (read tabL : Matrix (Fin 579) (Fin 579) ℤ).transpose := by
    have hr : ∀ r ∈ tabL.toList, r.size = 579 := fun r hr => by simpa using List.all_eq_true.mp FrontierFwd5CholQS1_S5.lRect r hr
    exact read_transpose_of_listsH tabL tabLT 579 579 hr (eqMatIntH_eq FrontierFwd5CholQS1_S5.lTransB)
  have hprod : (read tabG : Matrix (Fin 579) (Fin 579) ℤ) =
      (read tabL : Matrix (Fin 579) (Fin 579) ℤ) * (read tabL : Matrix (Fin 579) (Fin 579) ℤ).transpose := by
    rw [← hlt]; exact gram_eq
  have hasym : (read qS1Fwd : Matrix (Fin 579) (Fin 579) ℤ).transpose = (read qS1Fwd : Matrix (Fin 579) (Fin 579) ℤ) := by
    have hr : ∀ r ∈ qS1Fwd.toList, r.size = 579 := fun r hr => by simpa using List.all_eq_true.mp FrontierFwd5CholQS1_S5.aRect r hr
    exact (read_transpose_of_listsH qS1Fwd qS1Fwd 579 579 hr (eqMatIntH_eq FrontierFwd5CholQS1_S5.aSymB)).symm
  have hsym : (toReal (rationalTable (read qS1Fwd : Matrix (Fin 579) (Fin 579) ℤ) dFwd5)).IsHermitian := by
    change (toReal (rationalTable (read qS1Fwd : Matrix (Fin 579) (Fin 579) ℤ) dFwd5)).conjTranspose = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [toReal, rationalTable, Matrix.transpose_apply]
    have hij := congrFun (congrFun hasym i) j
    simp only [Matrix.transpose_apply] at hij
    rw [hij]
  have hok := FrontierFwd5CholQS1_S5.guardsFastOk
  unfold FrontierFwd5CholQS1_S5.checkGuardsFast at hok
  rw [forceIntH_eq, forceIntH_eq] at hok
  have hguards : All (fun i => rowSurplus qS1Fwd tabG (2 ^ 118) dFwd5 579 i = true) 579 := by
    refine all_of_lt 579 (fun i hi => ?_)
    have hs := FrontierFwd5CholQS1_S5.surplusRows_sound (Int.ofNat (2 ^ 118)) dFwd5 579 0 qS1Fwd.toList tabG.toList 579 i hok hi
    have hrow1 : qS1Fwd.toList.getD i #[] = row qS1Fwd i := by simp [row, List.getD_eq_getElem?_getD]
    have hrow2 : tabG.toList.getD i #[] = row tabG i := by simp [row, List.getD_eq_getElem?_getD]
    rw [Nat.zero_add, hrow1, hrow2, show (Int.ofNat (2 ^ 118) : ℤ) = (2 : ℤ) ^ 118 by norm_num] at hs
    unfold rowSurplus
    exact decide_eq_true hs
  exact integer_gram_repair_n (read qS1Fwd : Matrix (Fin 579) (Fin 579) ℤ) (read tabL) (read tabG) (2 ^ 118) dFwd5
    (by norm_num) (by norm_num [dFwd5]) hsym hprod
    (guards_of_tests qS1Fwd tabG (2 ^ 118) dFwd5 hguards)

theorem hQS_nonneg (y : N4 → ℝ) (hy0 : y 0 = 0) :
    0 ≤ ∑ i : N4, ∑ j : N4,
      (toReal (rationalTable (read sSbaseFwd : Matrix N4 N4 ℤ) dFwd5) i j -
       toReal (rationalTable (read wSbaseFwd : Matrix N4 N4 ℤ) dFwd5) i j) * (y i * y j) := by
  refine posDef579_quad_nonneg tab_posDef (fun i j => ?_) y hy0
  have h1 := qS1Fwd_eq i j
  simp only [toReal, rationalTable, h1, Int.cast_sub, sub_div, Rat.cast_sub]

#print axioms hQS_nonneg
end
end FrontierFwd5CholQS1
