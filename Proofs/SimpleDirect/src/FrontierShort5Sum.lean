/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   4-grade short-detector matrix sum checks (`benSTotInt`, `benWTotInt`, `cutSTotInt`)
   and assembled `SimpleReward` certificates (`short_cone_reward_V0` unconditional,
   plus `short_cone_reward_full` given `.inr` BEN and `PPT-DET` mixed moments). -/
import FrontierShort5ExactSums
import FrontierFwd5Data
import FrontierFwd5CholPS
import FrontierFwd5CholQS1
import FrontierShort5Grade1
import FrontierShort5Grade2
import FrontierShort5Grade3
import FrontierShort5Grade4
namespace FrontierShort5Sum
open Distinct67 Frontier580 Frontier580Finite5 FrontierFwd5Data
open FrontierFwd5CholPS FrontierFwd5CholQS1
open Frontier580ProductHelper
open Frontier318Finite (rationalTable toReal)
open Frontier318Linear (row item)
open FortyBoxArray (read)
open BigOperators

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/- Unconditional `V = 0` reward helpers (`0 <= gate z * ||lin u x||^2`) -/
theorem SimpleReward.of_ben_zero {F R : Type} [Fintype F] [Fintype R]
    (w : TMA.HeightWeight) (φ : F → N4) (u : R → N4 ⊕ F → ℝ) :
    SimpleReward w (benS φ u) (benW φ u) (fun _ _ => 0) 0 where
  le := fun T z => by
    rw [← ben_form φ u T z]
    exact mul_nonneg (gate_nonneg z) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  lim := MomentLimit.zero

theorem SimpleReward.of_cut_zero (w : TMA.HeightWeight) (cols : List Frontier318.Pair)
    (hc : ∀ a ∈ cols, ∀ b ∈ cols, ∀ t ∈ Frontier318.cutTerms a b, permitted4 t.2)
    (D : ℕ) (u : Rows) :
    SimpleReward w (cutS cols D u) 0 (fun _ _ => 0) 0 where
  le := fun T z => by
    rw [← cut_form cols hc D u T z]
    exact mul_nonneg (gate_nonneg z) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  lim := MomentLimit.zero

def SS_tot_R : Matrix N4 N4 ℝ :=
  toReal (rationalTable (read sSbaseFwd : Matrix N4 N4 ℤ) dFwd5) +
  toReal (rationalTable (read benSTotInt : Matrix N4 N4 ℤ) dFwd5) +
  toReal (rationalTable (read cutSTotInt : Matrix N4 N4 ℤ) denomStd5)

def WS_tot_R : Matrix N4 N4 ℝ :=
  toReal (rationalTable (read wStotFwd : Matrix N4 N4 ℤ) dFwd5)

private theorem WS_tot_R_split :
    WS_tot_R =
      toReal (rationalTable (read wSbaseFwd : Matrix N4 N4 ℤ) dFwd5) +
      toReal (rationalTable (read benWTotInt : Matrix N4 N4 ℤ) dFwd5) := by
  ext i j
  have hij := congrFun (congrFun wStotFwd_eq i) j
  simp only [Matrix.add_apply] at hij
  simp only [WS_tot_R, Matrix.add_apply, toReal, rationalTable, hij, Int.cast_add, add_div, Rat.cast_add]

private theorem rewardCongr4 {w : TMA.HeightWeight} {S W S' W' : Matrix N4 N4 ℝ}
    {ρ ρ' : JointSmoothStrata.Obs} {c c' : ℝ}
    (h : SimpleReward w S W ρ c) (hS : S = S') (hW : W = W') (hρ : ρ = ρ') (hc : c = c') :
    SimpleReward w S' W' ρ' c' := by
  subst hS hW hρ hc; exact h

theorem short_cone_reward_V0 (w : BHB.Weight) :
    SimpleReward w.toHeightWeight SS_tot_R WS_tot_R (fun _ _ => 0) 0 := by
  have hbase := SimpleReward.of_cone w.toHeightWeight
    (toReal (rationalTable (read sSbaseFwd : Matrix N4 N4 ℤ) dFwd5))
    (toReal (rationalTable (read wSbaseFwd : Matrix N4 N4 ℤ) dFwd5))
    hPS_nonneg hQS_nonneg
  have hb1 := SimpleReward.of_ben_zero w.toHeightWeight FrontierShort5Grade1.phiFin (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen1 2)
  have hb2 := SimpleReward.of_ben_zero w.toHeightWeight FrontierShort5Grade2.phiFin (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen2 7)
  have hb3 := SimpleReward.of_ben_zero w.toHeightWeight FrontierShort5Grade3.phiFin (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen3 17)
  have hb4 := SimpleReward.of_ben_zero w.toHeightWeight FrontierShort5Grade4.phiFin (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen4 37)
  have hc1 := SimpleReward.of_cut_zero w.toHeightWeight (detColumns 1) (fun _ ha _ hb _ ht => det_permitted (by omega) ha hb ht) uDen5 Frontier580Data5.uDet1
  have hc2 := SimpleReward.of_cut_zero w.toHeightWeight (detColumns 2) (fun _ ha _ hb _ ht => det_permitted (by omega) ha hb ht) uDen5 Frontier580Data5.uDet2
  have hc3 := SimpleReward.of_cut_zero w.toHeightWeight (detColumns 3) (fun _ ha _ hb _ ht => det_permitted (by omega) ha hb ht) uDen5 Frontier580Data5.uDet3
  have hc4 := SimpleReward.of_cut_zero w.toHeightWeight (detColumns 4) (fun _ ha _ hb _ ht => det_permitted (by omega) ha hb ht) uDen5 Frontier580Data5.uDet4
  have hsum := (((((((hbase.add hb1).add hb2).add hb3).add hb4).add hc1).add hc2).add hc3).add hc4
  refine rewardCongr4 hsum ?_ ?_ (by ext T z; ring) (by ring)
  · unfold SS_tot_R
    rw [benSTot_eq, cutSTot_eq]
    ext i j; simp only [Matrix.add_apply]; ring
  · rw [WS_tot_R_split, benWTot_eq]
    ext i j; simp only [Matrix.add_apply, Matrix.zero_apply]; ring

/-- Full 4-grade `SimpleReward` certificate yielding `(c_tot_num : ℝ) / (c_tot_den : ℝ)`. -/
def ShortInputsAll : Prop :=
  (∀ w : BHB.Weight, ShortDetectorInputs w.toHeightWeight (shortDetector 1) (benCol FrontierShort5Grade1.phiFin) FrontierShort5Grade1.gMatR FrontierShort5Grade1.cBenMatR) ∧
  (∀ w : BHB.Weight, ShortDetectorInputs w.toHeightWeight (shortDetector 2) (benCol FrontierShort5Grade2.phiFin) FrontierShort5Grade2.gMatR FrontierShort5Grade2.cBenMatR) ∧
  (∀ w : BHB.Weight, ShortDetectorInputs w.toHeightWeight (shortDetector 3) (benCol FrontierShort5Grade3.phiFin) FrontierShort5Grade3.gMatR FrontierShort5Grade3.cBenMatR) ∧
  (∀ w : BHB.Weight, ShortDetectorInputs w.toHeightWeight (shortDetector 4) (benCol FrontierShort5Grade4.phiFin) FrontierShort5Grade4.gMatR FrontierShort5Grade4.cBenMatR) ∧
  (∀ w : BHB.Weight, ShortDetectorInputs w.toHeightWeight (shortDetector 1) (cutCol (detColumns 1)) FrontierShort5Grade1.gMatR (fun j k => FrontierShort5Grade1.cDetMatR j (finCongr FrontierShort5Grade1.detCols_len k))) ∧
  (∀ w : BHB.Weight, ShortDetectorInputs w.toHeightWeight (shortDetector 2) (cutCol (detColumns 2)) FrontierShort5Grade2.gMatR (fun j k => FrontierShort5Grade2.cDetMatR j (finCongr FrontierShort5Grade2.detCols_len k))) ∧
  (∀ w : BHB.Weight, ShortDetectorInputs w.toHeightWeight (shortDetector 3) (cutCol (detColumns 3)) FrontierShort5Grade3.gMatR (fun j k => FrontierShort5Grade3.cDetMatR j (finCongr FrontierShort5Grade3.detCols_len k))) ∧
  (∀ w : BHB.Weight, ShortDetectorInputs w.toHeightWeight (shortDetector 4) (cutCol (detColumns 4)) FrontierShort5Grade4.gMatR (fun j k => FrontierShort5Grade4.cDetMatR j (finCongr FrontierShort5Grade4.detCols_len k)))

private theorem cut_reward_equiv {c : ℕ} {ncols : ℕ} (hlen : (detColumns c).length = ncols)
    (G : Matrix (Fin 6) (Fin 6) ℝ) (C V : Matrix (Fin 6) (Fin ncols) ℝ) (u : Rows) (r : Fin u.size) :
    rewardConst G (fun j k => C j (finCongr hlen k)) (fun j k => V j (finCongr hlen k))
      (rowR uDen5 u (detColumns c).length r) =
    rewardConst G C V (rowR uDen5 u ncols r) := by
  subst hlen; rfl

theorem short_cone_reward_full (hAll : ShortInputsAll) :
    ∃ ρ : JointSmoothStrata.Obs, ∀ w : BHB.Weight,
      SimpleReward w.toHeightWeight SS_tot_R WS_tot_R ρ ((c_tot_num : ℝ) / (c_tot_den : ℝ)) := by
  rcases hAll with ⟨hb1, hb2, hb3, hb4, hc1, hc2, hc3, hc4⟩
  refine ⟨?_, fun w => ?_⟩
  swap
  have hbase := SimpleReward.of_cone w.toHeightWeight
    (toReal (rationalTable (read sSbaseFwd : Matrix N4 N4 ℤ) dFwd5))
    (toReal (rationalTable (read wSbaseFwd : Matrix N4 N4 ℤ) dFwd5))
    hPS_nonneg hQS_nonneg
  have rB1 := SimpleReward.of_ben FrontierShort5Grade1.phiFin (hb1 w) (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen1 2) FrontierShort5Grade1.vBenMatR
  have rB2 := SimpleReward.of_ben FrontierShort5Grade2.phiFin (hb2 w) (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen2 7) FrontierShort5Grade2.vBenMatR
  have rB3 := SimpleReward.of_ben FrontierShort5Grade3.phiFin (hb3 w) (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen3 17) FrontierShort5Grade3.vBenMatR
  have rB4 := SimpleReward.of_ben FrontierShort5Grade4.phiFin (hb4 w) (FrontierPriceShort5.benRowR uDen5 Frontier580Data5.uBen4 37) FrontierShort5Grade4.vBenMatR
  have rC1 := SimpleReward.of_cut (detColumns 1) (fun _ ha _ hb _ ht => det_permitted (by omega) ha hb ht) (hc1 w) uDen5 Frontier580Data5.uDet1 (fun j k => FrontierShort5Grade1.vDetMatR j (finCongr FrontierShort5Grade1.detCols_len k))
  have rC2 := SimpleReward.of_cut (detColumns 2) (fun _ ha _ hb _ ht => det_permitted (by omega) ha hb ht) (hc2 w) uDen5 Frontier580Data5.uDet2 (fun j k => FrontierShort5Grade2.vDetMatR j (finCongr FrontierShort5Grade2.detCols_len k))
  have rC3 := SimpleReward.of_cut (detColumns 3) (fun _ ha _ hb _ ht => det_permitted (by omega) ha hb ht) (hc3 w) uDen5 Frontier580Data5.uDet3 (fun j k => FrontierShort5Grade3.vDetMatR j (finCongr FrontierShort5Grade3.detCols_len k))
  have rC4 := SimpleReward.of_cut (detColumns 4) (fun _ ha _ hb _ ht => det_permitted (by omega) ha hb ht) (hc4 w) uDen5 Frontier580Data5.uDet4 (fun j k => FrontierShort5Grade4.vDetMatR j (finCongr FrontierShort5Grade4.detCols_len k))
  have hsum := (((((((hbase.add rB1).add rB2).add rB3).add rB4).add rC1).add rC2).add rC3).add rC4
  refine hsum.congr ?_ ?_ ?_
  · unfold SS_tot_R
    rw [benSTot_eq, cutSTot_eq]
    ext i j; simp only [Matrix.add_apply]; ring
  · rw [WS_tot_R_split, benWTot_eq]
    ext i j; simp only [Matrix.add_apply, Matrix.zero_apply]; ring
  · simp_rw [cut_reward_equiv]
    rw [FrontierShort5Grade1.rewBen_eq, FrontierShort5Grade2.rewBen_eq,
        FrontierShort5Grade3.rewBen_eq, FrontierShort5Grade4.rewBen_eq,
        FrontierShort5Grade1.rewDet_eq, FrontierShort5Grade2.rewDet_eq,
        FrontierShort5Grade3.rewDet_eq, FrontierShort5Grade4.rewDet_eq]
    have hq := congrArg (Rat.cast : ℚ → ℝ) c_rewards_sum_eq
    push_cast at hq
    linarith

#print axioms short_cone_reward_V0
#print axioms short_cone_reward_full
end
end FrontierShort5Sum
