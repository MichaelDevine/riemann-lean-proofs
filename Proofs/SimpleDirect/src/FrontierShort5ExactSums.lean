/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   4-grade short-detector matrix sum checks (`benSTotInt`, `benWTotInt`, `cutSTotInt`)
   and assembled `SimpleReward` certificates (`short_cone_reward_V0` unconditional,
   plus `short_cone_reward_full` given `.inr` BEN and `PPT-DET` mixed moments). -/
import FrontierFwd5Data
import FrontierShort5Grade1
import FrontierShort5Grade2
import FrontierShort5Grade3
import FrontierShort5Grade4
namespace FrontierShort5Sum
open Distinct67 Frontier580 Frontier580Finite5 FrontierFwd5Data
open Frontier580ProductHelper
open Frontier318Finite (rationalTable toReal)
open Frontier318Linear (row item)
open FortyBoxArray (read)
open BigOperators

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def sum4Lists : List ℤ → List ℤ → List ℤ → List ℤ → List ℤ
  | a :: as, b :: bs, c :: cs, d :: ds => Int.add (Int.add (Int.add a b) c) d :: sum4Lists as bs cs ds
  | _, _, _, _ => []

private theorem sum4Lists_getD :
    ∀ (l1 l2 l3 l4 : List ℤ) (k : ℕ),
      k < l1.length → k < l2.length → k < l3.length → k < l4.length →
      (sum4Lists l1 l2 l3 l4).getD k 0 = l1.getD k 0 + l2.getD k 0 + l3.getD k 0 + l4.getD k 0
  | [], _, _, _, _, h1, _, _, _ => absurd h1 (by simp)
  | _ :: _, [], _, _, _, _, h2, _, _ => absurd h2 (by simp)
  | _ :: _, _ :: _, [], _, _, _, _, h3, _ => absurd h3 (by simp)
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, h4 => absurd h4 (by simp)
  | _ :: _, _ :: _, _ :: _, _ :: _, 0, _, _, _, _ => by
    simp only [sum4Lists, List.getD_cons_zero]
    rfl
  | _ :: l1, _ :: l2, _ :: l3, _ :: l4, k + 1, h1, h2, h3, h4 => by
    simp only [sum4Lists, List.getD_cons_succ]
    exact sum4Lists_getD l1 l2 l3 l4 k (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)

private def checkSum4Rows : List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → ℕ → Bool
  | _, _, _, _, _, 0 => true
  | rt :: ts, ra :: as, rb :: bs, rc :: cs, rd :: ds, k + 1 =>
    let la := ra.toList
    let lb := rb.toList
    let lc := rc.toList
    let ld := rd.toList
    Nat.beq la.length 580 && Nat.beq lb.length 580 &&
    Nat.beq lc.length 580 && Nat.beq ld.length 580 &&
    eqListIntH rt.toList (sum4Lists la lb lc ld) &&
    checkSum4Rows ts as bs cs ds k
  | _, _, _, _, _, _ + 1 => false

private theorem checkSum4Rows_get :
    ∀ (ts as bs cs ds : List (Array ℤ)) (L k : ℕ),
      checkSum4Rows ts as bs cs ds L = true → k < L →
      let la := ((as[k]?).getD #[]).toList
      let lb := ((bs[k]?).getD #[]).toList
      let lc := ((cs[k]?).getD #[]).toList
      let ld := ((ds[k]?).getD #[]).toList
      la.length = 580 ∧ lb.length = 580 ∧ lc.length = 580 ∧ ld.length = 580 ∧
      ((ts[k]?).getD #[]).toList = sum4Lists la lb lc ld
  | _, _, _, _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | [], _, _, _, _, _ + 1, _, h, _ => by simp [checkSum4Rows] at h
  | _ :: _, [], _, _, _, _ + 1, _, h, _ => by simp [checkSum4Rows] at h
  | _ :: _, _ :: _, [], _, _, _ + 1, _, h, _ => by simp [checkSum4Rows] at h
  | _ :: _, _ :: _, _ :: _, [], _, _ + 1, _, h, _ => by simp [checkSum4Rows] at h
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _ + 1, _, h, _ => by simp [checkSum4Rows] at h
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ + 1, 0, h, _ => by
    simp only [checkSum4Rows, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, heq⟩, _⟩
    exact ⟨ha, hb, hc, hd, eqListIntH_eq heq⟩
  | _ :: ts, _ :: as, _ :: bs, _ :: cs, _ :: ds, L + 1, k + 1, h, hk => by
    simp only [checkSum4Rows, Bool.and_eq_true] at h
    exact checkSum4Rows_get ts as bs cs ds L k h.2 (by omega)

private def checkSum4Mat (tot a b c d : FortyBoxArray.Rows) : Bool :=
  checkSum4Rows tot.toList a.toList b.toList c.toList d.toList 580

private theorem sum4Mat_eq (tot a b c d : FortyBoxArray.Rows) (h : checkSum4Mat tot a b c d = true) :
    (read tot : Matrix W4 W4 ℤ) =
      (read a : Matrix W4 W4 ℤ) + (read b : Matrix W4 W4 ℤ) +
      (read c : Matrix W4 W4 ℤ) + (read d : Matrix W4 W4 ℤ) := by
  apply Matrix.ext; intro i j
  obtain ⟨ha, hb, hc, hd, heq⟩ := checkSum4Rows_get tot.toList a.toList b.toList c.toList d.toList 580 i.val h i.isLt
  have hrow (m : FortyBoxArray.Rows) : (m.toList[i.val]?).getD #[] = row m i.val := by
    simp [row, Array.getElem?_toList]
  simp only [hrow] at ha hb hc hd heq
  have hget (m : FortyBoxArray.Rows) : (read m : Matrix W4 W4 ℤ) i j = (row m i.val).toList.getD j.val 0 := by
    change item (row m i.val) j.val = _
    simp [item, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  simp only [Matrix.add_apply, hget]
  rw [heq, sum4Lists_getD _ _ _ _ j.val
    (by rw [ha]; exact j.isLt) (by rw [hb]; exact j.isLt) (by rw [hc]; exact j.isLt) (by rw [hd]; exact j.isLt)]

private theorem benS_sum_ok :
    checkSum4Mat benSTotInt FrontierShort5Grade1.sBenLit FrontierShort5Grade2.sBenLit
      FrontierShort5Grade3.sBenLit FrontierShort5Grade4.sBenLit = true := by decide +kernel
private theorem benW_sum_ok :
    checkSum4Mat benWTotInt FrontierShort5Grade1.wBenLit FrontierShort5Grade2.wBenLit
      FrontierShort5Grade3.wBenLit FrontierShort5Grade4.wBenLit = true := by decide +kernel
private theorem cutS_sum_ok :
    checkSum4Mat cutSTotInt FrontierShort5Grade1.cutDetLit FrontierShort5Grade2.cutDetLit
      FrontierShort5Grade3.cutDetLit FrontierShort5Grade4.cutDetLit = true := by decide +kernel

theorem benSTot_eq :
    toReal (rationalTable (read benSTotInt : Matrix N4 N4 ℤ) dFwd5) =
      benS FrontierShort5Grade1.phiFin (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen1 2) +
      benS FrontierShort5Grade2.phiFin (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen2 7) +
      benS FrontierShort5Grade3.phiFin (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen3 17) +
      benS FrontierShort5Grade4.phiFin (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen4 37) := by
  rw [FrontierShort5Grade1.benSW_phiFin_eq.1, FrontierShort5Grade2.benSW_phiFin_eq.1,
      FrontierShort5Grade3.benSW_phiFin_eq.1, FrontierShort5Grade4.benSW_phiFin_eq.1]
  have hs := sum4Mat_eq _ _ _ _ _ benS_sum_ok
  ext i j
  have hij := congrFun (congrFun hs i) j
  simp only [Matrix.add_apply] at hij ⊢
  simp only [toReal, rationalTable, hij, Int.cast_add, add_div, Rat.cast_add]

theorem benWTot_eq :
    toReal (rationalTable (read benWTotInt : Matrix N4 N4 ℤ) dFwd5) =
      benW FrontierShort5Grade1.phiFin (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen1 2) +
      benW FrontierShort5Grade2.phiFin (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen2 7) +
      benW FrontierShort5Grade3.phiFin (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen3 17) +
      benW FrontierShort5Grade4.phiFin (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen4 37) := by
  rw [FrontierShort5Grade1.benSW_phiFin_eq.2, FrontierShort5Grade2.benSW_phiFin_eq.2,
      FrontierShort5Grade3.benSW_phiFin_eq.2, FrontierShort5Grade4.benSW_phiFin_eq.2]
  have hs := sum4Mat_eq _ _ _ _ _ benW_sum_ok
  ext i j
  have hij := congrFun (congrFun hs i) j
  simp only [Matrix.add_apply] at hij ⊢
  simp only [toReal, rationalTable, hij, Int.cast_add, add_div, Rat.cast_add]

theorem cutSTot_eq :
    toReal (rationalTable (read cutSTotInt : Matrix N4 N4 ℤ) denomStd5) =
      cutS (detColumns 1) uDen5 Frontier580Data5.uDet1 +
      cutS (detColumns 2) uDen5 Frontier580Data5.uDet2 +
      cutS (detColumns 3) uDen5 Frontier580Data5.uDet3 +
      cutS (detColumns 4) uDen5 Frontier580Data5.uDet4 := by
  rw [FrontierShort5Grade1.detCutS_eq, FrontierShort5Grade2.detCutS_eq,
      FrontierShort5Grade3.detCutS_eq, FrontierShort5Grade4.detCutS_eq]
  have hs := sum4Mat_eq _ _ _ _ _ cutS_sum_ok
  ext i j
  have hij := congrFun (congrFun hs i) j
  simp only [Matrix.add_apply] at hij ⊢
  simp only [toReal, rationalTable, hij, Int.cast_add, add_div, Rat.cast_add]

end
end FrontierShort5Sum
