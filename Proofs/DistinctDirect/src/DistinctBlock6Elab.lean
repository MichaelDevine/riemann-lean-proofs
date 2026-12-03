/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Soundness of `checkLfDirect6` (`1 ≤ m ≤ 5`) and zero-witness elaborators
   `frontier_lf6_block`, `frontier_ppt6_block`, `frontier_ppt21_block`, and `frontier_ppt12_block`.
   Apache-2.0. -/
import DistinctPriceBlock6

namespace DistinctBlock6Elab
open Lean Elab Command Meta
open Frontier580 Frontier580Character Frontier580Structural FrontierPriceVB4 FrontierPriceLF4 FrontierPricePPT4
open DistinctPriceBlock6 FrontierWords BigOperators
open Frontier318 (RawWord Pair Term Column normal swap plusPair wordPair lfTerms cutTerms kernelTerms directed taps
  tap_weight directed_mem sorted)
open Frontier318Linear (row item scalar)
open Frontier318Materialize

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false
set_option linter.unusedVariables false

theorem lf_direct6_sound (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 5) (B : Option ℕ) (hB : B.getD 10 ≤ 10)
    (u : Frontier580.Rows) (colArr : Array ℤ) (hOk : checkLfDirect6 m B u colArr = true)
    (v : IntBank4) (j : N4) :
    packBank4 xField (iscatter6 m v (.b5 (.std ⟨.lf4 B, u⟩))) j = packBank4 xField v j + item colArr j.val := by
  unfold checkLfDirect6 at hOk
  rw [strictOfList_eq forceListNat forceListNat_eq,
      strictBuildLutTree_eq,
      strictOfList_eq forceInt forceInt_eq] at hOk
  try dsimp only at hOk
  set cacheT := BTree.ofList [] 11 Frontier580WordCache.cache.toList
  generalize buildLutTree = lutT at hOk
  set xVecT := BTree.ofList 0 11 xVec.toList
  cases hInfoOpt : buildColInfos cacheT lutT xVecT (lfCols B) with
  | none => rw [hInfoOpt] at hOk; cases hOk
  | some infos =>
    rw [hInfoOpt] at hOk
    try dsimp only at hOk
    obtain ⟨hILen, hIGet⟩ := buildColInfos_spec (lfCols B) infos hInfoOpt
    set cols := infos.length
    set uRows := u.toList.map Array.toList
    by_cases hRect : (decide (cols < 2048) && uRows.all (fun r => decide (r.length = cols))) = true
    · rw [hRect] at hOk
      try dsimp only at hOk
      rw [if_neg (by decide)] at hOk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hRect
      obtain ⟨hCols512, hRowLen⟩ := hRect
      set rank := uRows.length
      have hRankEq : rank = u.size := by simp [rank, uRows]
      rw [strictOfList_eq forceColInfo forceColInfo_eq,
          strictOfList_eq forceListInt forceListInt_eq,
          strictOfList_eq forceBTreeInt forceBTreeInt_eq,
          strictOfList_eq forceBTreeInt forceBTreeInt_eq] at hOk
      try dsimp only at hOk
      rw [strictOfList_eq forceListInt forceListInt_eq,
          strictOfList_eq forceListInt forceListInt_eq] at hOk
      try dsimp only at hOk
      rw [strictOfList_eq forceBTreeInt forceBTreeInt_eq] at hOk
      try dsimp only at hOk
      set infoT := BTree.ofList colInfoDflt 11 infos
      set uColT := BTree.ofList [] 11 (transposeL cols uRows)
      set hxT := BTree.ofList [] 4 ((List.range 10).map (buildHxRow cols rank infoT uColT false))
      set axT := BTree.ofList [] 4 ((List.range 10).map (buildHxRow cols rank infoT uColT true))
      set shaT := BTree.ofList (BTree.zero 4) 4 ((List.range 10).map (fun a =>
        let ha := BTree.get hxT a
        BTree.ofList 0 4 ((List.range 10).map (fun b => dotList ha (BTree.get axT b)))))
      have hkx_eq := kxT6_eq m hm
      have htap_eq := tapT_eq
      generalize BTree.ofList (BTree.zero 4) 4 ((kxTab6 m).toList.map (fun r => BTree.ofList 0 4 r.toList)) = kxT at hOk hkx_eq
      generalize BTree.ofList (BTree.zero 5) 4 (tapTab.toList.map (fun r => BTree.ofList 0 5 r.toList)) = tapT at hOk htap_eq
      cases hAH : scatterAH cols cacheT lutT kxT tapT infoT uColT
          (scatterAA cols cacheT lutT kxT tapT infoT uColT axT
            (scatterHH cols cacheT lutT kxT tapT infoT uColT hxT
              (scatterHA kxT tapT shaT))) with
      | none => rw [hAH] at hOk; cases hOk
      | some accFinal =>
        simp only [hAH, decide_eq_true_eq] at hOk
        have hColItem : item colArr j.val = BTree.get accFinal j.val := by
          have hget := congrArg (fun l : List ℤ => (l[j.val]?).getD 0) hOk
          simp only [List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
            Array.getElem?_toList] at hget
          exact hget.symm
        rw [hColItem]
        have hInfoSpec (p : Fin cols) :
            let c := (lfCols B)[p.val]'(by omega)
            let inf := BTree.get infoT p.val
            c.bin < 10 ∧ inf.1 = c.bin ∧ inf.2.1 = c.anti ∧ inf.2.2.1 < 580 ∧
            (Frontier580WordCache.cache[inf.2.2.1]?.getD [] = inf.2.2.2.1) ∧
            inf.2.2.2.1 = c.w ∧ inf.2.2.2.2 = mon xField c.w := by
          have hs := hIGet p.val (by omega)
          have hAt : BTree.get infoT p.val = (infos[p.val]?).getD colInfoDflt :=
            BTree.get_ofList colInfoDflt 11 infos p.val (by omega)
          try dsimp only at hs ⊢
          rw [hAt]
          exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1.trans hs.2.2.2.2.2.1.symm, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
        have huColLen (p : ℕ) (hp : p < cols) : (BTree.get uColT p).length = rank := by
          have hpT : p < (transposeL cols uRows).length := by
            rw [transposeL_length cols uRows hRowLen]; exact hp
          rw [BTree.get_ofList [] 11 _ p (by omega), List.getElem?_eq_getElem hpT, Option.getD_some]
          exact transposeL_mem_length cols uRows hRowLen _ (List.getElem_mem hpT)
        have huColGet (p : Fin cols) (r : Fin rank) :
            ((BTree.get uColT p.val)[r.val]?).getD 0 = coord u r.val p.val := by
          have hpT : p.val < (transposeL cols uRows).length := by
            rw [transposeL_length cols uRows hRowLen]; exact p.isLt
          rw [BTree.get_ofList [] 11 _ p.val (by omega), List.getElem?_eq_getElem hpT, Option.getD_some]
          have htd := transposeL_getD cols uRows hRowLen r.val p.val
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpT, Option.getD_some] at htd
          rw [htd]
          have hr' : r.val < u.toList.length := by simpa [rank, uRows] using r.isLt
          have hrSz : r.val < u.size := by omega
          simp [uRows, List.getElem?_map, List.getElem?_eq_getElem hr', Array.getElem?_eq_getElem hrSz, coord, Array.getElem?_toList]
        have hGramCol (p q : Fin cols) :
            dotList (BTree.get uColT p.val) (BTree.get uColT q.val) = intGram u p.val q.val := by
          rw [dotList_eq_sum _ _ rank (huColLen p.val p.isLt) (huColLen q.val q.isLt)]
          have hgr : intGram u p.val q.val = ∑ r : Fin rank, coord u r.val p.val * coord u r.val q.val := by
            rw [gram_int, ← Fin.sum_congr' _ hRankEq.symm]; rfl
          rw [hgr]
          apply Finset.sum_congr rfl; intro r _
          rw [huColGet p r, huColGet q r]
        have hhxSpec (a : Fin 10) :
            (BTree.get hxT a.val).length = rank ∧
            ∀ r : Fin rank, ((BTree.get hxT a.val)[r.val]?).getD 0 =
              ∑ p : Fin cols,
                let inf := BTree.get infoT p.val
                if inf.1 = a.val ∧ inf.2.1 = false then coord u r.val p.val * mon xField inf.2.2.2.1 else 0 := by
          rw [BTree.get_ofList [] 4 _ a.val (by omega), List.getElem?_map, List.getElem?_range a.isLt,
            Option.map_some, Option.getD_some]
          obtain ⟨hl, hg⟩ := buildHxRow_spec cols rank infoT uColT huColLen false a.val
          refine ⟨hl, fun r => ?_⟩
          rw [hg r.val r.isLt, Finset.sum_range]
          apply Finset.sum_congr rfl; intro p _
          have hs := hInfoSpec p
          try dsimp only at hs ⊢
          split_ifs
          · rw [huColGet p r, hs.2.2.2.2.2.2, ← hs.2.2.2.2.2.1]
          · rfl
        have haxSpec (b : Fin 10) :
            (BTree.get axT b.val).length = rank ∧
            ∀ r : Fin rank, ((BTree.get axT b.val)[r.val]?).getD 0 =
              ∑ q : Fin cols,
                let inf := BTree.get infoT q.val
                if inf.1 = b.val ∧ inf.2.1 = true then coord u r.val q.val * mon xField inf.2.2.2.1 else 0 := by
          rw [BTree.get_ofList [] 4 _ b.val (by omega), List.getElem?_map, List.getElem?_range b.isLt,
            Option.map_some, Option.getD_some]
          obtain ⟨hl, hg⟩ := buildHxRow_spec cols rank infoT uColT huColLen true b.val
          refine ⟨hl, fun r => ?_⟩
          rw [hg r.val r.isLt, Finset.sum_range]
          apply Finset.sum_congr rfl; intro q _
          have hs := hInfoSpec q
          try dsimp only at hs ⊢
          split_ifs
          · rw [huColGet q r, hs.2.2.2.2.2.2, ← hs.2.2.2.2.2.1]
          · rfl
        have hshaGet (a b : Fin 10) :
            BTree.get (BTree.get shaT a.val) b.val =
              dotList (BTree.get hxT a.val) (BTree.get axT b.val) := by
          rw [BTree.get_ofList _ 4 _ a.val (by omega), List.getElem?_map, List.getElem?_range a.isLt,
            Option.map_some, Option.getD_some, BTree.get_ofList 0 4 _ b.val (by omega),
            List.getElem?_map, List.getElem?_range b.isLt, Option.map_some, Option.getD_some]
        let binOf (p : Fin cols) : Fin 10 := ⟨(BTree.get infoT p.val).1, by have hs := hInfoSpec p; exact hs.2.1 ▸ hs.1⟩
        let antiOf (p : Fin cols) : Bool := (BTree.get infoT p.val).2.1
        let wOf (p : Fin cols) : RawWord := (BTree.get infoT p.val).2.2.2.1
        obtain ⟨tAA, hoAA, hStepAH⟩ := scatterAH_spec m hkx_eq htap_eq (fun p => (binOf p).isLt) hAH
        obtain ⟨tHH, hoHH, hStepAA⟩ := scatterAA_spec m hkx_eq htap_eq
          (fun p => by have hs := hInfoSpec p; exact ⟨(binOf p).isLt, hs.2.2.2.1, hs.2.2.2.2.1⟩) hoAA
        obtain ⟨tHA, hoHA, hStepHH⟩ := scatterHH_spec m hkx_eq htap_eq
          (fun q => by have hs := hInfoSpec q; exact ⟨(binOf q).isLt, hs.2.2.2.1, hs.2.2.2.2.1⟩) hoHH
        obtain ⟨hwfHA, hGetHA⟩ := scatterHA_spec m hkx_eq htap_eq hoHA
        obtain ⟨hwfHH, hGetHH⟩ := hStepHH hwfHA
        obtain ⟨hwfAA, hGetAA⟩ := hStepAA hwfHH
        obtain ⟨_, hGetAH⟩ := hStepAH hwfAA
        simp only [iscatter6, iscatter5, iscatter4]
        rw [packBank4_iexpand (lfColumns4 B) u (lfTerms m) (fun _ ha _ hb _ ht => lf4_permitted hB ha hb m ht) v xField j]
        apply congrArg (packBank4 xField v j + ·)
        have hcsLen : (lfColumns4 B).length = cols := by rw [lfColumns4_eq, hILen]
        let eLen : Fin cols ≃ Fin (lfColumns4 B).length := finCongr hcsLen.symm
        rw [← Equiv.sum_comp eLen]
        simp_rw [← Equiv.sum_comp eLen]
        have hColEq (p : Fin cols) :
            (lfColumns4 B).get (eLen p) = ⟨(binOf p).val, antiOf p, wOf p⟩ := by
          have hs := hInfoSpec p
          have hq : (lfColumns4 B)[p.val]? = (lfCols B)[p.val]? := by rw [lfColumns4_eq]
          have hp1 : p.val < (lfColumns4 B).length := by omega
          have hp2 : p.val < (lfCols B).length := by omega
          rw [List.getElem?_eq_getElem hp1, List.getElem?_eq_getElem hp2] at hq
          have he := Option.some.inj hq
          simpa [List.get_eq_getElem, eLen, binOf, antiOf, wOf, hs.2.1, hs.2.2.1, hs.2.2.2.2.2.1] using he
        have hTermEq (p q : Fin cols) :
            intGram u (eLen p).val (eLen q).val *
              ((lfTerms m ((lfColumns4 B).get (eLen p)) ((lfColumns4 B).get (eLen q))).map (fun t =>
                if index4 t.2.2 = j then intWeight t.1 * mon xField t.2.1 else 0)).sum =
            lfPairTerm m (intGram u p.val q.val) ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ j := by
          have hpv : (eLen p).val = p.val := rfl
          have hqv : (eLen q).val = q.val := rfl
          rw [hpv, hqv, hColEq p, hColEq q]; rfl
        trans (∑ p : Fin cols, ∑ q : Fin cols,
            lfPairTerm m (intGram u p.val q.val) ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ j)
        · apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro q _
          exact hTermEq p q
        have hsplit4 :
            (∑ p : Fin cols, ∑ q : Fin cols,
              lfPairTerm m (intGram u p.val q.val) ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ j) =
            (((∑ p : Fin cols, ∑ q : Fin cols, if antiOf p = false ∧ antiOf q = true then
                lfPairTerm m (intGram u p.val q.val) ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ j else 0) +
              (∑ p : Fin cols, ∑ q : Fin cols, if antiOf p = false ∧ antiOf q = false then
                lfPairTerm m (intGram u p.val q.val) ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ j else 0)) +
              (∑ p : Fin cols, ∑ q : Fin cols, if antiOf p = true ∧ antiOf q = true then
                lfPairTerm m (intGram u p.val q.val) ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ j else 0)) +
              (∑ p : Fin cols, ∑ q : Fin cols, if antiOf p = true ∧ antiOf q = false then
                lfPairTerm m (intGram u p.val q.val) ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ j else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
          cases antiOf p <;> cases antiOf q <;> simp
        have hshaExp (a b : Fin 10) :
            BTree.get (BTree.get shaT a.val) b.val =
              ∑ p : Fin cols, ∑ q : Fin cols,
                if ((binOf p).val = a.val ∧ antiOf p = false) ∧ ((binOf q).val = b.val ∧ antiOf q = true) then
                  intGram u p.val q.val * (mon xField (wOf p) * mon xField (wOf q)) else 0 := by
          rw [hshaGet a b, dotList_eq_sum _ _ rank (hhxSpec a).1 (haxSpec b).1]
          simp_rw [(hhxSpec a).2, (haxSpec b).2, Finset.sum_mul, Finset.mul_sum]
          calc
            (∑ r : Fin rank, ∑ p : Fin cols, ∑ q : Fin cols,
              (if (BTree.get infoT p.val).1 = a.val ∧ (BTree.get infoT p.val).2.1 = false then
                coord u r.val p.val * mon xField (BTree.get infoT p.val).2.2.2.1 else 0) *
              (if (BTree.get infoT q.val).1 = b.val ∧ (BTree.get infoT q.val).2.1 = true then
                coord u r.val q.val * mon xField (BTree.get infoT q.val).2.2.2.1 else 0))
              = ∑ p : Fin cols, ∑ r : Fin rank, ∑ q : Fin cols, _ := Finset.sum_comm
            _ = ∑ p : Fin cols, ∑ q : Fin cols, ∑ r : Fin rank, _ := by
                apply Finset.sum_congr rfl; intro p _; exact Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
                change _ = if ((BTree.get infoT p.val).1 = a.val ∧ (BTree.get infoT p.val).2.1 = false) ∧
                  ((BTree.get infoT q.val).1 = b.val ∧ (BTree.get infoT q.val).2.1 = true) then
                  intGram u p.val q.val * (mon xField (BTree.get infoT p.val).2.2.2.1 * mon xField (BTree.get infoT q.val).2.2.2.1) else 0
                by_cases hp : (BTree.get infoT p.val).1 = a.val ∧ (BTree.get infoT p.val).2.1 = false <;>
                  by_cases hq : (BTree.get infoT q.val).1 = b.val ∧ (BTree.get infoT q.val).2.1 = true
                · simp only [hp, hq, and_self, ite_true]
                  have hgr : intGram u p.val q.val = ∑ r : Fin rank, coord u r.val p.val * coord u r.val q.val := by
                    rw [gram_int, ← Fin.sum_congr' _ hRankEq.symm]; rfl
                  rw [hgr, Finset.sum_mul]
                  apply Finset.sum_congr rfl; intro r _; ring
                · simp [hp, hq]
                · simp [hp, hq]
                · simp [hp, hq]
        have hDotHx (a : Fin 10) (q : Fin cols) :
            dotList (BTree.get hxT a.val) (BTree.get uColT q.val) =
              ∑ p : Fin cols, if (binOf p).val = a.val ∧ antiOf p = false then
                intGram u p.val q.val * mon xField (wOf p) else 0 := by
          rw [dotList_eq_sum _ _ rank (hhxSpec a).1 (huColLen q.val q.isLt)]
          simp_rw [(hhxSpec a).2, huColGet q, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p _
          change _ = if (BTree.get infoT p.val).1 = a.val ∧ (BTree.get infoT p.val).2.1 = false then
            intGram u p.val q.val * mon xField (BTree.get infoT p.val).2.2.2.1 else 0
          split_ifs
          · have hgr : intGram u p.val q.val = ∑ r : Fin rank, coord u r.val p.val * coord u r.val q.val := by
              rw [gram_int, ← Fin.sum_congr' _ hRankEq.symm]; rfl
            rw [hgr, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro r _; ring
          · simp
        have hDotAx (b : Fin 10) (p : Fin cols) :
            dotList (BTree.get axT b.val) (BTree.get uColT p.val) =
              ∑ q : Fin cols, if (binOf q).val = b.val ∧ antiOf q = true then
                intGram u p.val q.val * mon xField (wOf q) else 0 := by
          rw [dotList_eq_sum _ _ rank (haxSpec b).1 (huColLen p.val p.isLt)]
          simp_rw [(haxSpec b).2, huColGet p, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro q _
          change _ = if (BTree.get infoT q.val).1 = b.val ∧ (BTree.get infoT q.val).2.1 = true then
            intGram u p.val q.val * mon xField (BTree.get infoT q.val).2.2.2.1 else 0
          split_ifs
          · have hgr : intGram u p.val q.val = ∑ r : Fin rank, coord u r.val p.val * coord u r.val q.val := by
              rw [gram_int, ← Fin.sum_congr' _ hRankEq.symm]; rfl
            rw [hgr, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro r _; ring
          · simp
        rw [hsplit4, hGetAH j, hGetAA j, hGetHH j, hGetHA j]
        have hpHA := lf_piece_ha_eq m (fun p q => intGram u p.val q.val) binOf antiOf wOf
          (fun a b => BTree.get (BTree.get shaT a.val) b.val) hshaExp j
        have hpHH := lf_piece_hh_eq m (fun p q => intGram u p.val q.val) binOf antiOf wOf
          (fun a q => dotList (BTree.get hxT a.val) (BTree.get uColT q.val)) hDotHx j
        have hpAA := lf_piece_aa_eq m (fun p q => intGram u p.val q.val) binOf antiOf wOf
          (fun b p => dotList (BTree.get axT b.val) (BTree.get uColT p.val)) hDotAx j
        have hpAH := lf_piece_ah_eq m (fun p q => intGram u p.val q.val) binOf antiOf wOf j
        rw [hpHA, hpHH, hpAA, hpAH]
        congr 1
        apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
        try dsimp only [binOf, antiOf, wOf]
        rw [hGramCol p q]
    · have hRectF : (decide (cols < 2048) && uRows.all (fun r => decide (r.length = cols))) = false :=
        Bool.eq_false_iff.mpr hRect
      rw [hRectF] at hOk
      simp only [Bool.not_false, ite_true] at hOk
      cases hOk

elab "frontier_lf6_block " id:ident mNum:num bTerm:term:max uId:ident : command => do
  let m := mNum.getNat
  unless 1 ≤ m ∧ m ≤ 5 do throwError "m must be between 1 and 5"
  let (bExpr, bVal) ← liftTermElabM do
    let optNat := mkApp (mkConst ``Option [.zero]) (mkConst ``Nat)
    let e ← Term.elabTerm bTerm (some optNat)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let v ← unsafe evalExpr (Option Nat) (← inferType e) e
    return (e, v)
  let (uExpr, uVal) ← liftTermElabM do
    let e ← Term.elabTerm uId (some (mkConst ``Frontier580.Rows))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let v ← unsafe evalExpr Frontier580.Rows (← inferType e) e
    return (e, v)
  let ns := (← getCurrNamespace) ++ id.getId
  let cache := Frontier580WordCache.cache
  let mut lut : Array Nat := Array.replicate 194481 0
  for i in [:580] do
    lut := lut.set! (fastCode cache[i]!) i
  let kx := kxTab6 m
  let tp := tapTab
  let xv := xVec
  let cs := lfCols bVal
  let metaArr : Array (ℕ × Bool × ℕ) := (cs.map fun c => (c.bin, c.anti, fastIdxMeta lut c.w)).toArray
  let cols := metaArr.size
  let rank := uVal.size
  let uT : FortyBoxArray.Rows := Array.ofFn fun p : Fin cols => Array.ofFn fun r : Fin rank =>
    item (row uVal r.val) p.val
  let hxTab : FortyBoxArray.Rows := Array.ofFn fun a : Fin 10 => Array.ofFn fun r : Fin rank =>
    let rowU := row uVal r.val
    (Array.range cols).foldl (fun acc p =>
      let mp := metaArr[p]!
      if mp.1 = a.val ∧ !mp.2.1 then acc + item rowU p * item xv mp.2.2 else acc) 0
  let axTab : FortyBoxArray.Rows := Array.ofFn fun b : Fin 10 => Array.ofFn fun r : Fin rank =>
    let rowU := row uVal r.val
    (Array.range cols).foldl (fun acc q =>
      let mq := metaArr[q]!
      if mq.1 = b.val ∧ mq.2.1 then acc + item rowU q * item xv mq.2.2 else acc) 0
  let shaTab : FortyBoxArray.Rows := Array.ofFn fun a : Fin 10 => Array.ofFn fun b : Fin 10 =>
    scalar (row hxTab a.val) (row axTab b.val) rank
  let mut colMut : Array Int := Array.replicate 580 0
  let ha0 : ℤ := ((List.range 10).map (fun a => ((List.range 10).map (fun b =>
    item (row kx a) b * item (row shaTab a) b)).sum)).sum
  colMut := colMut.set! 0 (colMut[0]! + ha0)
  for c in [:20] do
    let vc : ℤ := ((List.range 10).map (fun a => ((List.range (10 - a)).map (fun d =>
      item (row tp d) c * item (row shaTab a) (a + d))).sum)).sum
    colMut := colMut.set! (c + 1) (colMut[c + 1]! + vc)
  for p in [:cols] do
    let mp := metaArr[p]!
    let uColP := row uT p
    if !mp.2.1 then
      let b := mp.1
      let hq : Array Int := Array.ofFn fun a : Fin 10 => scalar (row hxTab a.val) uColP rank
      let v0 : ℤ := ((List.range 10).map (fun a => item (row kx a) b * hq[a]!)).sum
      colMut := colMut.set! mp.2.2 (colMut[mp.2.2]! + v0)
      for c in [:min 20 (2 * (b + 1))] do
        let d := fastIdxMeta lut (c :: cache[mp.2.2]!)
        let vy : ℤ := ((List.range (b + 1)).map (fun a => item (row tp (b - a)) c * hq[a]!)).sum
        colMut := colMut.set! d (colMut[d]! + vy)
    else
      let a := mp.1
      let ap : Array Int := Array.ofFn fun b : Fin 10 => scalar (row axTab b.val) uColP rank
      let v0 : ℤ := ((List.range 10).map (fun b => item (row kx a) b * ap[b]!)).sum
      colMut := colMut.set! mp.2.2 (colMut[mp.2.2]! + v0)
      for c in [:min 20 (2 * (10 - a))] do
        let d := fastIdxMeta lut (c :: cache[mp.2.2]!)
        let vy : ℤ := ((List.range (10 - a)).map (fun dl => item (row tp dl) c * ap[a + dl]!)).sum
        colMut := colMut.set! d (colMut[d]! + vy)
      for q in [:cols] do
        let mq := metaArr[q]!
        if !mq.2.1 then
          let g := scalar uColP (row uT q) rank
          let wBoth := cache[mp.2.2]! ++ cache[mq.2.2]!
          let d0 := fastIdxMeta lut wBoth
          colMut := colMut.set! d0 (colMut[d0]! + item (row kx a) mq.1 * g)
          if a ≤ mq.1 then
            for c in [:min 20 (2 * (mq.1 - a + 1))] do
              let dy := fastIdxMeta lut (c :: wBoth)
              colMut := colMut.set! dy (colMut[dy]! + item (row tp (mq.1 - a)) c * g)
  let colList ← liftTermElabM <| mkListLit (mkConst ``Int) (colMut.map mkSigned).toList
  let colBody := mkApp2 (mkConst ``Array.mk [.zero]) (mkConst ``Int) colList
  let colName := ns.str "col"
  liftCoreM <| addDecl <| .defnDecl {
    name := colName, levelParams := [],
    type := mkApp (mkConst ``Array [.zero]) (mkConst ``Int),
    value := colBody, hints := .regular 1, safety := .safe
  }
  let colE := mkConst colName
  let okName := ns.str "ok"
  let okTy ← liftTermElabM do
    let t ← mkEq (mkApp4 (mkConst ``checkLfDirect6) (mkNatLit m) bExpr uExpr colE) (mkConst ``Bool.true)
    instantiateMVars t
  let okPf ← liftTermElabM <| mkEqRefl (mkConst ``Bool.true)
  liftCoreM <| addDecl <| .thmDecl {name := okName, levelParams := [], type := okTy, value := okPf}
  let hBPf ← liftTermElabM do
    let p ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``Option.getD #[bExpr, mkNatLit 10], mkNatLit 10])
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars p
  let hmPf ← liftTermElabM do
    let p ← mkDecideProof (mkAnd (← mkAppM ``LE.le #[mkNatLit 1, mkNatLit m]) (← mkAppM ``LE.le #[mkNatLit m, mkNatLit 5]))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars p
  let pf := mkAppN (mkConst ``lf_direct6_sound) #[mkNatLit m, hmPf, bExpr, hBPf, uExpr, colE, mkConst okName]
  let ty ← liftTermElabM do
    let t ← inferType pf
    instantiateMVars t
  liftCoreM <| addDecl <| .thmDecl {name := ns, levelParams := [], type := ty, value := pf}

def computeMixColMeta (nw nv m : ℕ) (cs : List (ℕ × Pair)) (uVal : Frontier580.Rows) : Array Int := Id.run do
  let cache := Frontier580WordCache.cache
  let mut lut : Array Nat := Array.replicate 194481 0
  for i in [:580] do
    lut := lut.set! (fastCode cache[i]!) i
  let kx := kxTab6 m
  let tp := tapTab
  let xv := xVec
  let metaArr : Array (ℕ × ℕ × ℕ) := (cs.map fun c => (c.1, fastIdxMeta lut c.2.1, fastIdxMeta lut c.2.2)).toArray
  let cols := metaArr.size
  let rank := uVal.size
  let leftTab : FortyBoxArray.Rows := Array.ofFn fun g1 : Fin (10 * nv) => Array.ofFn fun r : Fin rank =>
    let rowU := row uVal r.val
    (Array.range cols).foldl (fun acc p =>
      let mp := metaArr[p]!
      if nv * mp.1 + mp.2.2 = g1.val then acc + item rowU p * item xv mp.2.1 else acc) 0
  let rightTab : FortyBoxArray.Rows := Array.ofFn fun g2 : Fin (10 * nw) => Array.ofFn fun r : Fin rank =>
    let rowU := row uVal r.val
    (Array.range cols).foldl (fun acc q =>
      let mq := metaArr[q]!
      if nw * mq.1 + mq.2.1 = g2.val then acc + item rowU q * item xv mq.2.2 else acc) 0
  let mut colMut : Array Int := Array.replicate 580 0
  for g2 in [:10 * nw] do
    let rRow := row rightTab g2
    if !(rRow.toList.all (· == 0)) then
      let a2 := g2 / nw
      let iw2 := g2 % nw
      for iv1 in [:nv] do
        let hq : Array Int := Array.ofFn fun a1 : Fin 10 => scalar (row leftTab (nv * a1.val + iv1)) rRow rank
        if !(hq.toList.all (· == 0)) then
          let bw := cache[iv1]! ++ cache[iw2]!
          let v0 : ℤ := ((List.range 10).map (fun a1 => item (row kx a1) a2 * hq[a1]!)).sum
          if v0 != 0 then
            let d0 := fastIdxMeta lut bw
            colMut := colMut.set! d0 (colMut[d0]! + v0)
          for c in [:min 20 (2 * (a2 + 1))] do
            let vy : ℤ := ((List.range (a2 + 1)).map (fun a1 => item (row tp (a2 - a1)) c * hq[a1]!)).sum
            if vy != 0 then
              let dy := fastIdxMeta lut (c :: bw)
              colMut := colMut.set! dy (colMut[dy]! + vy)
  return colMut

def elabMixBlock (nw nv m B : ℕ) (csFn soundFn : Name) (id : Ident) (uId : Ident) : CommandElabM Unit := do
  unless 1 ≤ m ∧ m ≤ 5 do throwError "m must be between 1 and 5"
  let (uExpr, uVal) ← liftTermElabM do
    let e ← Term.elabTerm uId (some (mkConst ``Frontier580.Rows))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let v ← unsafe evalExpr Frontier580.Rows (← inferType e) e
    return (e, v)
  let csVal ← liftTermElabM do
    let e := mkApp (mkConst csFn) (mkNatLit B)
    unsafe evalExpr (List (ℕ × Pair)) (← inferType e) e
  let ns := (← getCurrNamespace) ++ id.getId
  let colMut := computeMixColMeta nw nv m csVal uVal
  let colList ← liftTermElabM <| mkListLit (mkConst ``Int) (colMut.map mkSigned).toList
  let colBody := mkApp2 (mkConst ``Array.mk [.zero]) (mkConst ``Int) colList
  let colName := ns.str "col"
  liftCoreM <| addDecl <| .defnDecl {
    name := colName, levelParams := [],
    type := mkApp (mkConst ``Array [.zero]) (mkConst ``Int),
    value := colBody, hints := .regular 1, safety := .safe
  }
  let colE := mkConst colName
  let okName := ns.str "ok"
  let csExpr := mkApp (mkConst csFn) (mkNatLit B)
  let okTy ← liftTermElabM do
    let t ← mkEq (mkAppN (mkConst ``checkPptMix) #[mkNatLit nw, mkNatLit nv, mkNatLit m, csExpr, uExpr, colE])
      (mkConst ``Bool.true)
    instantiateMVars t
  let okPf ← liftTermElabM <| mkEqRefl (mkConst ``Bool.true)
  liftCoreM <| addDecl <| .thmDecl {name := okName, levelParams := [], type := okTy, value := okPf}
  let hmPf ← liftTermElabM do
    let p ← mkDecideProof (mkAnd (← mkAppM ``LE.le #[mkNatLit 1, mkNatLit m]) (← mkAppM ``LE.le #[mkNatLit m, mkNatLit 5]))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars p
  let pf := mkAppN (mkConst soundFn) #[mkNatLit m, hmPf, mkNatLit B, uExpr, colE, mkConst okName]
  let ty ← liftTermElabM do
    let t ← inferType pf
    instantiateMVars t
  liftCoreM <| addDecl <| .thmDecl {name := ns, levelParams := [], type := ty, value := pf}

elab "frontier_ppt6_block " id:ident mNum:num bNum:num uId:ident : command =>
  elabMixBlock 21 21 mNum.getNat bNum.getNat ``pptCols ``ppt6_direct_sound id uId

elab "frontier_ppt21_block " id:ident mNum:num bNum:num uId:ident : command =>
  elabMixBlock 116 21 mNum.getNat bNum.getNat ``ppt21Cols ``ppt21_direct_sound id uId

elab "frontier_ppt12_block " id:ident mNum:num bNum:num uId:ident : command =>
  elabMixBlock 21 116 mNum.getNat bNum.getNat ``ppt12Cols ``ppt12_direct_sound id uId

#print axioms lf_direct6_sound
end DistinctBlock6Elab
