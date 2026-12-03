/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Unconditional RH analytic-to-checker bridge discharging all 4 `BEN` grades and all 4 `PPT-DET`
   grades of `FrontierShort5Sum.ShortInputsAll` from `C1`'s `ShortForwardWords.short_ben_inputs`
   and `ShortPptDet.short_pptdet_inputs`. -/
import ShortForwardWords
import ShortPptDet
import FrontierShort5Grade1
import FrontierShort5Grade2
import FrontierShort5Grade3
import FrontierShort5Grade4
noncomputable section
namespace FrontierShortBridge5
open Distinct67 Frontier580 Frontier580Finite5
open Frontier318Finite (rationalTable toReal)
open Frontier318Linear (row item)
open FortyBoxArray (read)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem benWords_same (c : ℕ) : FrontierPriceShort5.benWords c = Frontier580.benWords c := by
  unfold FrontierPriceShort5.benWords Frontier580.benWords; rfl

private theorem get_finCongr_eq {α : Type} {l1 l2 : List α} {n : ℕ}
    (hl : l1 = l2) (hn : l1.length = n) (f : Fin n) :
    l1.get (finCongr hn.symm f) = l2.get (finCongr (hl ▸ hn).symm f) := by
  subst hl; rfl

private theorem benCol_inr_congr {m : ℕ} {φ : Fin m → N4} {l : List N4} (hm : l.length = m)
    (hφ : ∀ f, φ f = l.get (finCongr hm.symm f)) (f : Fin m) :
    benCol φ (.inr f) = benCol l.get (.inr (finCongr hm.symm f)) := by
  funext T z; simp only [benCol, hφ f]

private def checkBenInr (c f_len : ℕ) (denCben : ℤ) (cBenFull : FortyBoxArray.Rows) : Bool :=
  let bw := FrontierPriceShort5.benWordsFast c
  (List.finRange 6).all fun j =>
    (List.range f_len).all fun fk =>
      let idx := (bw[fk]?).getD 0
      let w := (Frontier580WordCache.cache[idx.val]?).getD []
      let prod := (denCben : ℚ) * Frontier580.shortForwardWord (shortH c) j.val w
      Nat.beq prod.den 1 && Frontier580ProductHelper.eqIntH prod.num (item (row cBenFull j.val) (580 + fk))

private theorem benInr_eq_of_check {c f_len : ℕ} {denCben : ℤ} (hden : (denCben : ℚ) ≠ 0)
    {cBenFull : FortyBoxArray.Rows}
    (hlen : (Frontier580.benWords c).length = f_len)
    (hok : checkBenInr c f_len denCben cBenFull = true)
    (j : Fin 6) (f : Fin f_len) :
    FrontierPriceShort5.matToSum f_len
      (toReal (rationalTable (read cBenFull : Matrix (Fin 6) (Fin (580 + f_len)) ℤ) denCben)) j (.inr f) =
    ((Frontier580.shortForwardWord (shortH c) j.val
      (FrontierWords.indexedWord4 ((Frontier580.benWords c).get (finCongr hlen.symm f))) : ℚ) : ℝ) := by
  have hj := List.all_eq_true.mp hok j (List.mem_finRange j)
  have hf_raw := List.all_eq_true.mp hj f.val (List.mem_range.mpr f.isLt)
  simp only [Bool.and_eq_true] at hf_raw
  have hf : (((denCben : ℚ) * Frontier580.shortForwardWord (shortH c) j.val
      ((Frontier580WordCache.cache[(((FrontierPriceShort5.benWordsFast c)[f.val]?).getD 0).val]?).getD [])).den = 1 ∧
      ((denCben : ℚ) * Frontier580.shortForwardWord (shortH c) j.val
        ((Frontier580WordCache.cache[(((FrontierPriceShort5.benWordsFast c)[f.val]?).getD 0).val]?).getD [])).num =
      item (row cBenFull j.val) (580 + f.val)) :=
    ⟨Nat.beq_eq.mp hf_raw.1, Frontier580ProductHelper.eqIntH_eq hf_raw.2⟩
  have hbw_eq : FrontierPriceShort5.benWordsFast c = Frontier580.benWords c :=
    (FrontierPriceShort5.benWords_eq c).symm.trans (benWords_same c)
  have hlt : f.val < (Frontier580.benWords c).length := by
    rw [hlen]; exact f.isLt
  have hidx : ((FrontierPriceShort5.benWordsFast c)[f.val]?).getD 0 =
      (Frontier580.benWords c).get (finCongr hlen.symm f) := by
    rw [hbw_eq, List.getElem?_eq_getElem hlt, Option.getD_some, List.get_eq_getElem]
    rfl
  have hw : (Frontier580WordCache.cache[(((FrontierPriceShort5.benWordsFast c)[f.val]?).getD 0).val]?).getD [] =
      FrontierWords.indexedWord4 ((Frontier580.benWords c).get (finCongr hlen.symm f)) := by
    rw [hidx, Frontier580WordCache.entry]
  rw [hw] at hf
  set q := Frontier580.shortForwardWord (shortH c) j.val
      (FrontierWords.indexedWord4 ((Frontier580.benWords c).get (finCongr hlen.symm f)))
  have hrat : (((denCben : ℚ) * q).num : ℚ) = (denCben : ℚ) * q := by
    have := Rat.num_div_den ((denCben : ℚ) * q)
    rw [hf.1, Nat.cast_one, div_one] at this
    exact this
  have hcell : (read cBenFull : Matrix (Fin 6) (Fin (580 + f_len)) ℤ) j (FrontierPriceShort5.benColEquiv f_len (.inr f)) =
      item (row cBenFull j.val) (580 + f.val) := rfl
  have hq : ((read cBenFull : Matrix (Fin 6) (Fin (580 + f_len)) ℤ) j (FrontierPriceShort5.benColEquiv f_len (.inr f)) : ℚ) / (denCben : ℚ) = q := by
    rw [hcell, ← hf.2, hrat, mul_div_cancel_left₀ _ hden]
  simp only [FrontierPriceShort5.matToSum, toReal, rationalTable, hq]

private theorem benInr1_ok : checkBenInr 1 2 FrontierShort5Grade1.denCben FrontierShort5Grade1.cBenFull = true := by decide +kernel
private theorem benInr2_ok : checkBenInr 2 7 FrontierShort5Grade2.denCben FrontierShort5Grade2.cBenFull = true := by decide +kernel
private theorem benInr3_ok : checkBenInr 3 17 FrontierShort5Grade3.denCben FrontierShort5Grade3.cBenFull = true := by decide +kernel
private theorem benInr4_ok : checkBenInr 4 37 FrontierShort5Grade4.denCben FrontierShort5Grade4.cBenFull = true := by decide +kernel

theorem shortBen1_ok (rh : RiemannHypothesis) (w : BHB.Weight) :
    ShortDetectorInputs w.toHeightWeight (shortDetector 1) (benCol FrontierShort5Grade1.phiFin)
      FrontierShort5Grade1.gMatR FrontierShort5Grade1.cBenMatR := by
  refine FrontierShort5Grade1.shortBenInputs_of_inr rh w (fun j f => ?_)
  have hlen : (Frontier580.benWords 1).length = 2 := (benWords_same 1) ▸ FrontierShort5Grade1.benWords_len
  have hm := (short_ben_inputs rh w (c := 1) (by omega)).mixed j (.inr (finCongr hlen.symm f))
  have heq := benInr_eq_of_check (by norm_num [FrontierShort5Grade1.denCben]) hlen benInr1_ok j f
  have hcol := benCol_inr_congr (φ := FrontierShort5Grade1.phiFin) hlen
    (fun g => get_finCongr_eq (benWords_same 1) FrontierShort5Grade1.benWords_len g) f
  unfold FrontierShort5Grade1.cBenMatR
  rw [hcol, heq]; exact hm

theorem shortBen2_ok (rh : RiemannHypothesis) (w : BHB.Weight) :
    ShortDetectorInputs w.toHeightWeight (shortDetector 2) (benCol FrontierShort5Grade2.phiFin)
      FrontierShort5Grade2.gMatR FrontierShort5Grade2.cBenMatR := by
  refine FrontierShort5Grade2.shortBenInputs_of_inr rh w (fun j f => ?_)
  have hlen : (Frontier580.benWords 2).length = 7 := (benWords_same 2) ▸ FrontierShort5Grade2.benWords_len
  have hm := (short_ben_inputs rh w (c := 2) (by omega)).mixed j (.inr (finCongr hlen.symm f))
  have heq := benInr_eq_of_check (by norm_num [FrontierShort5Grade2.denCben]) hlen benInr2_ok j f
  have hcol := benCol_inr_congr (φ := FrontierShort5Grade2.phiFin) hlen
    (fun g => get_finCongr_eq (benWords_same 2) FrontierShort5Grade2.benWords_len g) f
  unfold FrontierShort5Grade2.cBenMatR
  rw [hcol, heq]; exact hm

theorem shortBen3_ok (rh : RiemannHypothesis) (w : BHB.Weight) :
    ShortDetectorInputs w.toHeightWeight (shortDetector 3) (benCol FrontierShort5Grade3.phiFin)
      FrontierShort5Grade3.gMatR FrontierShort5Grade3.cBenMatR := by
  refine FrontierShort5Grade3.shortBenInputs_of_inr rh w (fun j f => ?_)
  have hlen : (Frontier580.benWords 3).length = 17 := (benWords_same 3) ▸ FrontierShort5Grade3.benWords_len
  have hm := (short_ben_inputs rh w (c := 3) (by omega)).mixed j (.inr (finCongr hlen.symm f))
  have heq := benInr_eq_of_check (by norm_num [FrontierShort5Grade3.denCben]) hlen benInr3_ok j f
  have hcol := benCol_inr_congr (φ := FrontierShort5Grade3.phiFin) hlen
    (fun g => get_finCongr_eq (benWords_same 3) FrontierShort5Grade3.benWords_len g) f
  unfold FrontierShort5Grade3.cBenMatR
  rw [hcol, heq]; exact hm

theorem shortBen4_ok (rh : RiemannHypothesis) (w : BHB.Weight) :
    ShortDetectorInputs w.toHeightWeight (shortDetector 4) (benCol FrontierShort5Grade4.phiFin)
      FrontierShort5Grade4.gMatR FrontierShort5Grade4.cBenMatR := by
  refine FrontierShort5Grade4.shortBenInputs_of_inr rh w (fun j f => ?_)
  have hlen : (Frontier580.benWords 4).length = 37 := (benWords_same 4) ▸ FrontierShort5Grade4.benWords_len
  have hm := (short_ben_inputs rh w (c := 4) (by omega)).mixed j (.inr (finCongr hlen.symm f))
  have heq := benInr_eq_of_check (by norm_num [FrontierShort5Grade4.denCben]) hlen benInr4_ok j f
  have hcol := benCol_inr_congr (φ := FrontierShort5Grade4.phiFin) hlen
    (fun g => get_finCongr_eq (benWords_same 4) FrontierShort5Grade4.benWords_len g) f
  unfold FrontierShort5Grade4.cBenMatR
  rw [hcol, heq]; exact hm

private def checkPptDet (c d_len : ℕ) (denCdet : ℤ) (cDetLit : FortyBoxArray.Rows) : Bool :=
  let dc := FrontierPriceShort5.detCols c
  (List.finRange 6).all fun j =>
    (List.range d_len).all fun k =>
      let p := (dc[k]?).getD ([], [])
      let prod := (denCdet : ℚ) * pptDetQ (shortH c) j.val p
      Nat.beq prod.den 1 && Frontier580ProductHelper.eqIntH prod.num (item (row cDetLit j.val) k)

private theorem pptDet_eq_of_check {c d_len : ℕ} {denCdet : ℤ} (hden : (denCdet : ℚ) ≠ 0)
    {cDetLit : FortyBoxArray.Rows}
    (hlen : (detColumns c).length = d_len)
    (hok : checkPptDet c d_len denCdet cDetLit = true)
    (j : Fin 6) (k : Fin (detColumns c).length) :
    toReal (rationalTable (read cDetLit : Matrix (Fin 6) (Fin d_len) ℤ) denCdet) j (finCongr hlen k) =
    ((pptDetQ (shortH c) j.val ((detColumns c).get k) : ℚ) : ℝ) := by
  have hj := List.all_eq_true.mp hok j (List.mem_finRange j)
  have hk_raw := List.all_eq_true.mp hj k.val (List.mem_range.mpr (hlen ▸ k.isLt))
  simp only [Bool.and_eq_true] at hk_raw
  have hk : (((denCdet : ℚ) * pptDetQ (shortH c) j.val (((FrontierPriceShort5.detCols c)[k.val]?).getD ([], []))).den = 1 ∧
      ((denCdet : ℚ) * pptDetQ (shortH c) j.val (((FrontierPriceShort5.detCols c)[k.val]?).getD ([], []))).num =
      item (row cDetLit j.val) k.val) :=
    ⟨Nat.beq_eq.mp hk_raw.1, Frontier580ProductHelper.eqIntH_eq hk_raw.2⟩
  have hdc_eq : FrontierPriceShort5.detCols c = detColumns c :=
    (FrontierPriceShort5.detColumns_eq c).symm
  have hp : ((FrontierPriceShort5.detCols c)[k.val]?).getD ([], []) = (detColumns c).get k := by
    rw [hdc_eq, List.getElem?_eq_getElem k.isLt, Option.getD_some, List.get_eq_getElem]
  rw [hp] at hk
  set q := pptDetQ (shortH c) j.val ((detColumns c).get k)
  have hrat : (((denCdet : ℚ) * q).num : ℚ) = (denCdet : ℚ) * q := by
    have := Rat.num_div_den ((denCdet : ℚ) * q)
    rw [hk.1, Nat.cast_one, div_one] at this
    exact this
  have hcell : (read cDetLit : Matrix (Fin 6) (Fin d_len) ℤ) j (finCongr hlen k) =
      item (row cDetLit j.val) k.val := rfl
  have hq : ((read cDetLit : Matrix (Fin 6) (Fin d_len) ℤ) j (finCongr hlen k) : ℚ) / (denCdet : ℚ) = q := by
    rw [hcell, ← hk.2, hrat, mul_div_cancel_left₀ _ hden]
  simp only [toReal, rationalTable, hq]

private theorem pptDet1_ok : checkPptDet 1 57 FrontierShort5Grade1.denCdet FrontierShort5Grade1.cDetLit = true := by decide +kernel
private theorem pptDet2_ok : checkPptDet 2 85 FrontierShort5Grade2.denCdet FrontierShort5Grade2.cDetLit = true := by decide +kernel
private theorem pptDet3_ok : checkPptDet 3 105 FrontierShort5Grade3.denCdet FrontierShort5Grade3.cDetLit = true := by decide +kernel
private theorem pptDet4_ok : checkPptDet 4 117 FrontierShort5Grade4.denCdet FrontierShort5Grade4.cDetLit = true := by decide +kernel

theorem shortDet1_ok (rh : RiemannHypothesis) (w : BHB.Weight) :
    ShortDetectorInputs w.toHeightWeight (shortDetector 1) (cutCol (detColumns 1))
      FrontierShort5Grade1.gMatR (fun j k => FrontierShort5Grade1.cDetMatR j (finCongr FrontierShort5Grade1.detCols_len k)) := by
  refine FrontierShort5Grade1.shortDetInputs_of_mixed rh w (fun j k => ?_)
  have hm := (short_pptdet_inputs rh w (c := 1) (by omega)).mixed j k
  have heq := pptDet_eq_of_check (by norm_num [FrontierShort5Grade1.denCdet]) FrontierShort5Grade1.detCols_len pptDet1_ok j k
  change Distinct67.MomentLimit w.toHeightWeight _ (toReal _ j (finCongr FrontierShort5Grade1.detCols_len k))
  rw [heq]; exact hm

theorem shortDet2_ok (rh : RiemannHypothesis) (w : BHB.Weight) :
    ShortDetectorInputs w.toHeightWeight (shortDetector 2) (cutCol (detColumns 2))
      FrontierShort5Grade2.gMatR (fun j k => FrontierShort5Grade2.cDetMatR j (finCongr FrontierShort5Grade2.detCols_len k)) := by
  refine FrontierShort5Grade2.shortDetInputs_of_mixed rh w (fun j k => ?_)
  have hm := (short_pptdet_inputs rh w (c := 2) (by omega)).mixed j k
  have heq := pptDet_eq_of_check (by norm_num [FrontierShort5Grade2.denCdet]) FrontierShort5Grade2.detCols_len pptDet2_ok j k
  change Distinct67.MomentLimit w.toHeightWeight _ (toReal _ j (finCongr FrontierShort5Grade2.detCols_len k))
  rw [heq]; exact hm

theorem shortDet3_ok (rh : RiemannHypothesis) (w : BHB.Weight) :
    ShortDetectorInputs w.toHeightWeight (shortDetector 3) (cutCol (detColumns 3))
      FrontierShort5Grade3.gMatR (fun j k => FrontierShort5Grade3.cDetMatR j (finCongr FrontierShort5Grade3.detCols_len k)) := by
  refine FrontierShort5Grade3.shortDetInputs_of_mixed rh w (fun j k => ?_)
  have hm := (short_pptdet_inputs rh w (c := 3) (by omega)).mixed j k
  have heq := pptDet_eq_of_check (by norm_num [FrontierShort5Grade3.denCdet]) FrontierShort5Grade3.detCols_len pptDet3_ok j k
  change Distinct67.MomentLimit w.toHeightWeight _ (toReal _ j (finCongr FrontierShort5Grade3.detCols_len k))
  rw [heq]; exact hm

theorem shortDet4_ok (rh : RiemannHypothesis) (w : BHB.Weight) :
    ShortDetectorInputs w.toHeightWeight (shortDetector 4) (cutCol (detColumns 4))
      FrontierShort5Grade4.gMatR (fun j k => FrontierShort5Grade4.cDetMatR j (finCongr FrontierShort5Grade4.detCols_len k)) := by
  refine FrontierShort5Grade4.shortDetInputs_of_mixed rh w (fun j k => ?_)
  have hm := (short_pptdet_inputs rh w (c := 4) (by omega)).mixed j k
  have heq := pptDet_eq_of_check (by norm_num [FrontierShort5Grade4.denCdet]) FrontierShort5Grade4.detCols_len pptDet4_ok j k
  change Distinct67.MomentLimit w.toHeightWeight _ (toReal _ j (finCongr FrontierShort5Grade4.detCols_len k))
  rw [heq]; exact hm

def ShortDetInputsAll : Prop :=
  (∀ w : BHB.Weight, ShortDetectorInputs w.toHeightWeight (shortDetector 1) (cutCol (detColumns 1)) FrontierShort5Grade1.gMatR (fun j k => FrontierShort5Grade1.cDetMatR j (finCongr FrontierShort5Grade1.detCols_len k))) ∧
  (∀ w : BHB.Weight, ShortDetectorInputs w.toHeightWeight (shortDetector 2) (cutCol (detColumns 2)) FrontierShort5Grade2.gMatR (fun j k => FrontierShort5Grade2.cDetMatR j (finCongr FrontierShort5Grade2.detCols_len k))) ∧
  (∀ w : BHB.Weight, ShortDetectorInputs w.toHeightWeight (shortDetector 3) (cutCol (detColumns 3)) FrontierShort5Grade3.gMatR (fun j k => FrontierShort5Grade3.cDetMatR j (finCongr FrontierShort5Grade3.detCols_len k))) ∧
  (∀ w : BHB.Weight, ShortDetectorInputs w.toHeightWeight (shortDetector 4) (cutCol (detColumns 4)) FrontierShort5Grade4.gMatR (fun j k => FrontierShort5Grade4.cDetMatR j (finCongr FrontierShort5Grade4.detCols_len k)))

theorem shortDetAll_ok (rh : RiemannHypothesis) : ShortDetInputsAll :=
  ⟨shortDet1_ok rh, shortDet2_ok rh, shortDet3_ok rh, shortDet4_ok rh⟩

#print axioms shortBen1_ok
#print axioms shortBen2_ok
#print axioms shortBen3_ok
#print axioms shortBen4_ok
#print axioms shortDet1_ok
#print axioms shortDet2_ok
#print axioms shortDet3_ok
#print axioms shortDet4_ok
#print axioms shortDetAll_ok
end FrontierShortBridge5
end
