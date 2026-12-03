/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Soundness of the four scatter passes of the LF block checker.
   Degree-four port (580 words) of part of `FrontierPriceLF`. -/
import Frontier580LFScatter
namespace FrontierPriceLF4
open Lean Elab Command Meta
open Frontier580 Frontier580Character Frontier580Structural FrontierPriceVB4 FrontierWords BigOperators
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

/-! ### 5. Modular soundness lemmas for the 4 scatter passes -/

theorem kxT_eq (m : ℕ) (hm : m = 1 ∨ m = 2) (a b : Fin 10) :
    BTree.get (BTree.get (BTree.ofList (BTree.zero 4) 4 ((kxTab m).toList.map (fun r => BTree.ofList 0 4 r.toList))) a.val) b.val =
      kxVal m a.val b.val := by
  rw [BTree.get_ofList _ 4 _ a.val (by omega)]
  cases hrow : (kxTab m).toList[a.val]? with
  | none =>
    have hrow' : (kxTab m)[a.val]? = none := by simpa [Array.getElem?_toList] using hrow
    rw [List.getElem?_map, hrow, Option.map_none, Option.getD_none, BTree.get_zero]
    simpa [row, item, hrow'] using kxTab_eq m hm a b
  | some ra =>
    have hrow' : (kxTab m)[a.val]? = some ra := by simpa [Array.getElem?_toList] using hrow
    rw [List.getElem?_map, hrow, Option.map_some, Option.getD_some,
      BTree.get_ofList 0 4 _ b.val (by omega)]
    simpa [row, item, Array.getElem?_toList, hrow'] using kxTab_eq m hm a b

theorem tapT_eq (d : Fin 10) (c : Fin 20) :
    BTree.get (BTree.get (BTree.ofList (BTree.zero 5) 4 (tapTab.toList.map (fun r => BTree.ofList 0 5 r.toList))) d.val) c.val =
      tapWt d.val c.val := by
  rw [BTree.get_ofList _ 4 _ d.val (by omega)]
  cases hrow : tapTab.toList[d.val]? with
  | none =>
    have hrow' : tapTab[d.val]? = none := by simpa [Array.getElem?_toList] using hrow
    rw [List.getElem?_map, hrow, Option.map_none, Option.getD_none, BTree.get_zero]
    simpa [row, item, hrow'] using tapTab_eq d c
  | some rd =>
    have hrow' : tapTab[d.val]? = some rd := by simpa [Array.getElem?_toList] using hrow
    rw [List.getElem?_map, hrow, Option.map_some, Option.getD_some,
      BTree.get_ofList 0 5 _ c.val (by omega)]
    simpa [row, item, Array.getElem?_toList, hrow'] using tapTab_eq d c

theorem scatterHA_spec (m : ℕ) {kxT tapT shaT : BTree (BTree ℤ)} {tHA : BTree ℤ}
    (hkx : ∀ a b : Fin 10, BTree.get (BTree.get kxT a.val) b.val = kxVal m a.val b.val)
    (htap : ∀ d : Fin 10, ∀ c : Fin 20, BTree.get (BTree.get tapT d.val) c.val = tapWt d.val c.val)
    (hs : scatterHA kxT tapT shaT = some tHA) :
    BTree.WF 11 tHA ∧
    ∀ j : N4, BTree.get tHA j.val =
      ∑ a : Fin 10, ∑ b : Fin 10, BTree.get (BTree.get shaT a.val) b.val *
        ((if index4 [] = j then kxVal m a.val b.val else 0) +
         (if a.val ≤ b.val then ∑ c : Fin 20, if index4 [c.val] = j then tapWt (b.val - a.val) c.val else 0 else 0)) := by
  unfold scatterHA at hs
  set ha0 : ℤ := ((List.range 10).map (fun a =>
    let ka := BTree.get kxT a; let sa := BTree.get shaT a
    ((List.range 10).map (fun b => BTree.get ka b * BTree.get sa b)).sum)).sum
  set vc : ℕ → ℤ := fun c => ((List.range 10).map (fun a =>
    let sa := BTree.get shaT a
    ((List.range (10 - a)).map (fun d => BTree.get (BTree.get tapT d) c * BTree.get sa (a + d))).sum)).sum
  obtain ⟨t0, ho0, hfold⟩ := foldl_range_tree 20
    (fun c t => scatterAt (c + 1) (vc c) t)
    (fun c j => if c + 1 = j.val then vc c else 0)
    (fun c _ t t' hwf hst => scatterAt_nat_spec hwf hst)
    (scatterAt 0 ha0 (BTree.zero 11)) tHA hs
  have h0 := scatterAt_nat_spec (BTree.wf_zero 11) ho0
  obtain ⟨hwfHA, hgetHA⟩ := hfold h0.1
  refine ⟨hwfHA, fun j => ?_⟩
  rw [hgetHA j, h0.2 j, BTree.get_zero, zero_add, Finset.sum_range]
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · have hidx0 : (index4 [] = j) ↔ (0 = j.val) := by
      rw [index4_empty, Fin.ext_iff, Fin.val_zero]
    simp_rw [hidx0]
    by_cases hj0 : 0 = j.val
    · simp only [hj0, ite_true, ha0, list_range_sum]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      rw [hkx a b, mul_comm]
    · simp [hj0]
  · trans (∑ c : Fin 20, ∑ a : Fin 10, ∑ b : Fin 10,
        if a.val ≤ b.val then
          (if index4 [c.val] = j then BTree.get (BTree.get shaT a.val) b.val * tapWt (b.val - a.val) c.val else 0)
        else 0)
    · apply Finset.sum_congr rfl; intro c _
      have hsing : (index4 [c.val] = j) ↔ (c.val + 1 = j.val) := by
        rw [Fin.ext_iff, index_singleton]
      simp_rw [hsing]
      by_cases hcj : c.val + 1 = j.val
      · simp only [hcj, ite_true, vc, list_range_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [Fin.sum_univ_eq_sum_range (fun d => BTree.get (BTree.get tapT d) c.val * BTree.get (BTree.get shaT a.val) (a.val + d)),
            Fin.sum_univ_eq_sum_range (fun b => if a.val ≤ b then BTree.get (BTree.get shaT a.val) b * tapWt (b - a.val) c.val else 0),
            ← Finset.sum_filter]
        refine Finset.sum_bij (fun d _ => a.val + d) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_range, Finset.mem_filter] at hd ⊢; omega
        · intro d1 _ d2 _ h; omega
        · intro b hb; simp only [Finset.mem_filter, Finset.mem_range] at hb
          exact ⟨b - a.val, Finset.mem_range.mpr (by omega), by omega⟩
        · intro d hd
          have hd' : d < 10 := by simp only [Finset.mem_range] at hd; omega
          simp only [Nat.add_sub_cancel_left]; rw [htap ⟨d, hd'⟩ c, mul_comm]
      · simp [hcj]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      split_ifs with hle
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; split_ifs <;> ring
      · simp

theorem scatterHH_spec (m : ℕ) {cols : ℕ} {lutT : BTree ℕ} {kxT tapT : BTree (BTree ℤ)}
    {infoT : BTree ColInfo} {uColT hxT : BTree (List ℤ)}
    {o0 : Option (BTree ℤ)} {tHH : BTree ℤ}
    (hkx : ∀ a b : Fin 10, BTree.get (BTree.get kxT a.val) b.val = kxVal m a.val b.val)
    (htap : ∀ d : Fin 10, ∀ c : Fin 20, BTree.get (BTree.get tapT d.val) c.val = tapWt d.val c.val)
    (hinfo : ∀ q : Fin cols, (BTree.get infoT q.val).1 < 10 ∧ (BTree.get infoT q.val).2.2.1 < 580 ∧
      Frontier580WordCache.cache[(BTree.get infoT q.val).2.2.1]?.getD [] = (BTree.get infoT q.val).2.2.2.1)
    (hs : scatterHH cols (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT kxT tapT infoT uColT hxT o0 = some tHH) :
    ∃ t0, o0 = some t0 ∧ (BTree.WF 11 t0 →
      BTree.WF 11 tHH ∧
      ∀ j : N4, BTree.get tHH j.val = BTree.get t0 j.val +
        ∑ q : Fin cols,
          let inf := BTree.get infoT q.val
          if inf.2.1 = false then
            (if index4 inf.2.2.2.1 = j then
              ∑ a : Fin 10, kxVal m a.val inf.1 * dotList (BTree.get hxT a.val) (BTree.get uColT q.val) else 0) +
            (∑ c : Fin 20, if index4 (c.val :: inf.2.2.2.1) = j then
              ∑ a : Fin 10, (if a.val ≤ inf.1 then tapWt (inf.1 - a.val) c.val * dotList (BTree.get hxT a.val) (BTree.get uColT q.val) else 0)
             else 0)
          else 0) := by
  unfold scatterHH at hs
  simp only [strictOfList_eq forceInt forceInt_eq] at hs
  set cacheT := BTree.ofList [] 11 Frontier580WordCache.cache.toList
  obtain ⟨t0, ho0, hfold⟩ := foldl_range_tree cols
    (fun q t =>
      let inf := BTree.get infoT q
      if inf.2.1 then some t else
      let b := inf.1; let wq := inf.2.2.1; let w := inf.2.2.2.1
      let uCol := BTree.get uColT q
      let hqT : BTree ℤ := BTree.ofList 0 4 ((List.range 10).map (fun a => dotList (BTree.get hxT a) uCol))
      let v0 : ℤ := ((List.range 10).map (fun a => BTree.get (BTree.get kxT a) b * BTree.get hqT a)).sum
      let o1 := scatterAt wq v0 t
      (List.range (min 20 (2 * (b + 1)))).foldl (fun acc2 c => acc2.bind fun t2 =>
        let vy : ℤ := ((List.range (b + 1)).map (fun a =>
          BTree.get (BTree.get tapT (b - a)) c * BTree.get hqT a)).sum
        scatterWord cacheT lutT (c :: w) vy t2) o1)
    (fun q j =>
      let inf := BTree.get infoT q
      if inf.2.1 = false then
        (if index4 inf.2.2.2.1 = j then
          ∑ a : Fin 10, kxVal m a.val inf.1 * dotList (BTree.get hxT a.val) (BTree.get uColT q) else 0) +
        (∑ c : Fin 20, if index4 (c.val :: inf.2.2.2.1) = j then
          ∑ a : Fin 10, (if a.val ≤ inf.1 then tapWt (inf.1 - a.val) c.val * dotList (BTree.get hxT a.val) (BTree.get uColT q) else 0)
         else 0)
      else 0)
    (fun q hq t t' hwf hst => by
      try dsimp only at hst ⊢
      set inf := BTree.get infoT q
      cases hant : inf.2.1
      · simp only [hant, Bool.false_eq_true, ite_false, ite_true] at hst ⊢
        obtain ⟨hb10, hwq318, hce⟩ := hinfo ⟨q, hq⟩
        change inf.1 < 10 at hb10
        change inf.2.2.1 < 580 at hwq318
        change Frontier580WordCache.cache[inf.2.2.1]?.getD [] = inf.2.2.2.1 at hce
        set hqT : BTree ℤ := BTree.ofList 0 4 ((List.range 10).map (fun a => dotList (BTree.get hxT a) (BTree.get uColT q)))
        have hhqGet (a : ℕ) (ha : a < 10) : BTree.get hqT a = dotList (BTree.get hxT a) (BTree.get uColT q) := by
          rw [BTree.get_ofList 0 4 _ a (by omega)]
          simp [List.getElem?_map, List.getElem?_range ha]
        set vy : ℕ → ℤ := fun c => ((List.range (inf.1 + 1)).map (fun a =>
          BTree.get (BTree.get tapT (inf.1 - a)) c * BTree.get hqT a)).sum
        obtain ⟨t1, ho1, hinner⟩ := foldl_range_tree (min 20 (2 * (inf.1 + 1)))
          (fun c t2 => scatterWord cacheT lutT (c :: inf.2.2.2.1) (vy c) t2)
          (fun c j => if index4 (c :: inf.2.2.2.1) = j then vy c else 0)
          (fun c _ t2 t2' hwf2 hs2 => scatterWord_spec hwf2 hs2)
          _ t' hst
        have hidxW : index4 inf.2.2.2.1 = ⟨inf.2.2.1, hwq318⟩ := by
          rw [← hce, Frontier580WordCache.entry ⟨inf.2.2.1, hwq318⟩, index_cache_eq]
        have hs0 := scatterAt_nat_spec hwf ho1
        obtain ⟨hwf', hget'⟩ := hinner hs0.1
        refine ⟨hwf', fun j => ?_⟩
        rw [hget' j, hs0.2 j, add_assoc]
        congr 1; congr 1
        · have heqW : (inf.2.2.1 = j.val) ↔ (index4 inf.2.2.2.1 = j) := by
            rw [hidxW, Fin.ext_iff]
          simp only [heqW]
          split_ifs
          · rw [list_range_sum]
            apply Finset.sum_congr rfl; intro a _
            rw [hkx a ⟨inf.1, hb10⟩, hhqGet a.val a.isLt]
          · rfl
        · rw [Fin.sum_univ_eq_sum_range (fun c =>
              if index4 (c :: inf.2.2.2.1) = j then
                ∑ a : Fin 10, (if a.val ≤ inf.1 then tapWt (inf.1 - a.val) c * dotList (BTree.get hxT a.val) (BTree.get uColT q) else 0)
              else 0)]
          have hsub : Finset.range (min 20 (2 * (inf.1 + 1))) ⊆ Finset.range 20 :=
            Finset.range_mono (Nat.min_le_left _ _)
          trans (∑ c ∈ Finset.range (min 20 (2 * (inf.1 + 1))),
              if index4 (c :: inf.2.2.2.1) = j then
                ∑ a : Fin 10, (if a.val ≤ inf.1 then tapWt (inf.1 - a.val) c * dotList (BTree.get hxT a.val) (BTree.get uColT q) else 0)
              else 0)
          · apply Finset.sum_congr rfl; intro c hc
            have hc20 : c < 20 := Finset.mem_range.mp (hsub hc)
            split_ifs
            · simp only [vy, list_range_sum]
              rw [Fin.sum_univ_eq_sum_range (fun a => BTree.get (BTree.get tapT (inf.1 - a)) c * BTree.get hqT a),
                  Fin.sum_univ_eq_sum_range (fun a => if a ≤ inf.1 then tapWt (inf.1 - a) c * dotList (BTree.get hxT a) (BTree.get uColT q) else 0),
                  ← Finset.sum_filter]
              have hfeq : (Finset.range 10).filter (fun a => a ≤ inf.1) = Finset.range (inf.1 + 1) := by
                ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
              rw [hfeq]
              apply Finset.sum_congr rfl; intro a ha
              have ha' : a ≤ inf.1 := by simp only [Finset.mem_range] at ha; omega
              rw [htap ⟨inf.1 - a, by omega⟩ ⟨c, hc20⟩, hhqGet a (by omega)]
            · rfl
          · refine Finset.sum_subset hsub ?_
            intro c hc20 hcnot
            simp only [Finset.mem_range, not_lt] at hc20 hcnot
            have hge : 2 * (inf.1 + 1) ≤ c := by omega
            split_ifs
            · apply Finset.sum_eq_zero; intro a _
              split_ifs with hle
              · rw [tapWt_eq_zero_of_ge (by omega), zero_mul]
              · rfl
            · rfl
      · simp only [hant, ite_true, Option.some.injEq, Bool.true_eq_false, ite_false] at hst ⊢
        subst hst
        exact ⟨hwf, fun _ => by simp⟩)
    o0 tHH hs
  refine ⟨t0, ho0, fun hwf0 => ?_⟩
  obtain ⟨hwfHH, hgetHH⟩ := hfold hwf0
  exact ⟨hwfHH, fun j => by rw [hgetHH j, Finset.sum_range]⟩

theorem scatterAA_spec (m : ℕ) {cols : ℕ} {lutT : BTree ℕ} {kxT tapT : BTree (BTree ℤ)}
    {infoT : BTree ColInfo} {uColT axT : BTree (List ℤ)}
    {o0 : Option (BTree ℤ)} {tAA : BTree ℤ}
    (hkx : ∀ a b : Fin 10, BTree.get (BTree.get kxT a.val) b.val = kxVal m a.val b.val)
    (htap : ∀ d : Fin 10, ∀ c : Fin 20, BTree.get (BTree.get tapT d.val) c.val = tapWt d.val c.val)
    (hinfo : ∀ p : Fin cols, (BTree.get infoT p.val).1 < 10 ∧ (BTree.get infoT p.val).2.2.1 < 580 ∧
      Frontier580WordCache.cache[(BTree.get infoT p.val).2.2.1]?.getD [] = (BTree.get infoT p.val).2.2.2.1)
    (hs : scatterAA cols (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT kxT tapT infoT uColT axT o0 = some tAA) :
    ∃ t0, o0 = some t0 ∧ (BTree.WF 11 t0 →
      BTree.WF 11 tAA ∧
      ∀ j : N4, BTree.get tAA j.val = BTree.get t0 j.val +
        ∑ p : Fin cols,
          let inf := BTree.get infoT p.val
          if inf.2.1 = true then
            (if index4 inf.2.2.2.1 = j then
              ∑ b : Fin 10, kxVal m inf.1 b.val * dotList (BTree.get axT b.val) (BTree.get uColT p.val) else 0) +
            (∑ c : Fin 20, if index4 (c.val :: inf.2.2.2.1) = j then
              ∑ b : Fin 10, (if inf.1 ≤ b.val then tapWt (b.val - inf.1) c.val * dotList (BTree.get axT b.val) (BTree.get uColT p.val) else 0)
             else 0)
          else 0) := by
  unfold scatterAA at hs
  simp only [strictOfList_eq forceInt forceInt_eq] at hs
  set cacheT := BTree.ofList [] 11 Frontier580WordCache.cache.toList
  obtain ⟨t0, ho0, hfold⟩ := foldl_range_tree cols
    (fun p t =>
      let inf := BTree.get infoT p
      if !inf.2.1 then some t else
      let a := inf.1; let wp := inf.2.2.1; let w := inf.2.2.2.1
      let uCol := BTree.get uColT p
      let apT : BTree ℤ := BTree.ofList 0 4 ((List.range 10).map (fun b => dotList (BTree.get axT b) uCol))
      let ka := BTree.get kxT a
      let v0 : ℤ := ((List.range 10).map (fun b => BTree.get ka b * BTree.get apT b)).sum
      let o1 := scatterAt wp v0 t
      (List.range (min 20 (2 * (10 - a)))).foldl (fun acc2 c => acc2.bind fun t2 =>
        let vy : ℤ := ((List.range (10 - a)).map (fun d =>
          BTree.get (BTree.get tapT d) c * BTree.get apT (a + d))).sum
        scatterWord cacheT lutT (c :: w) vy t2) o1)
    (fun p j =>
      let inf := BTree.get infoT p
      if inf.2.1 = true then
        (if index4 inf.2.2.2.1 = j then
          ∑ b : Fin 10, kxVal m inf.1 b.val * dotList (BTree.get axT b.val) (BTree.get uColT p) else 0) +
        (∑ c : Fin 20, if index4 (c.val :: inf.2.2.2.1) = j then
          ∑ b : Fin 10, (if inf.1 ≤ b.val then tapWt (b.val - inf.1) c.val * dotList (BTree.get axT b.val) (BTree.get uColT p) else 0)
         else 0)
      else 0)
    (fun p hp t t' hwf hst => by
      try dsimp only at hst ⊢
      set inf := BTree.get infoT p
      cases hant : inf.2.1
      · simp only [hant, Bool.not_false, ite_true, Option.some.injEq, Bool.false_eq_true, ite_false] at hst ⊢
        subst hst
        exact ⟨hwf, fun _ => by simp⟩
      · simp only [hant, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hst ⊢
        obtain ⟨ha10, hwp318, hce⟩ := hinfo ⟨p, hp⟩
        change inf.1 < 10 at ha10
        change inf.2.2.1 < 580 at hwp318
        change Frontier580WordCache.cache[inf.2.2.1]?.getD [] = inf.2.2.2.1 at hce
        set apT : BTree ℤ := BTree.ofList 0 4 ((List.range 10).map (fun b => dotList (BTree.get axT b) (BTree.get uColT p)))
        have hapGet (b : ℕ) (hb : b < 10) : BTree.get apT b = dotList (BTree.get axT b) (BTree.get uColT p) := by
          rw [BTree.get_ofList 0 4 _ b (by omega)]
          simp [List.getElem?_map, List.getElem?_range hb]
        set vy : ℕ → ℤ := fun c => ((List.range (10 - inf.1)).map (fun d =>
          BTree.get (BTree.get tapT d) c * BTree.get apT (inf.1 + d))).sum
        obtain ⟨t1, ho1, hinner⟩ := foldl_range_tree (min 20 (2 * (10 - inf.1)))
          (fun c t2 => scatterWord cacheT lutT (c :: inf.2.2.2.1) (vy c) t2)
          (fun c j => if index4 (c :: inf.2.2.2.1) = j then vy c else 0)
          (fun c _ t2 t2' hwf2 hs2 => scatterWord_spec hwf2 hs2)
          _ t' hst
        have hidxW : index4 inf.2.2.2.1 = ⟨inf.2.2.1, hwp318⟩ := by
          rw [← hce, Frontier580WordCache.entry ⟨inf.2.2.1, hwp318⟩, index_cache_eq]
        have hs0 := scatterAt_nat_spec hwf ho1
        obtain ⟨hwf', hget'⟩ := hinner hs0.1
        refine ⟨hwf', fun j => ?_⟩
        rw [hget' j, hs0.2 j, add_assoc]
        congr 1; congr 1
        · have heqW : (inf.2.2.1 = j.val) ↔ (index4 inf.2.2.2.1 = j) := by
            rw [hidxW, Fin.ext_iff]
          simp only [heqW]
          split_ifs
          · rw [list_range_sum]
            apply Finset.sum_congr rfl; intro b _
            rw [hkx ⟨inf.1, ha10⟩ b, hapGet b.val b.isLt]
          · rfl
        · rw [Fin.sum_univ_eq_sum_range (fun c =>
              if index4 (c :: inf.2.2.2.1) = j then
                ∑ b : Fin 10, (if inf.1 ≤ b.val then tapWt (b.val - inf.1) c * dotList (BTree.get axT b.val) (BTree.get uColT p) else 0)
              else 0)]
          have hsub : Finset.range (min 20 (2 * (10 - inf.1))) ⊆ Finset.range 20 :=
            Finset.range_mono (Nat.min_le_left _ _)
          trans (∑ c ∈ Finset.range (min 20 (2 * (10 - inf.1))),
              if index4 (c :: inf.2.2.2.1) = j then
                ∑ b : Fin 10, (if inf.1 ≤ b.val then tapWt (b.val - inf.1) c * dotList (BTree.get axT b.val) (BTree.get uColT p) else 0)
              else 0)
          · apply Finset.sum_congr rfl; intro c hc
            have hc20 : c < 20 := Finset.mem_range.mp (hsub hc)
            split_ifs
            · simp only [vy, list_range_sum]
              rw [Fin.sum_univ_eq_sum_range (fun d => BTree.get (BTree.get tapT d) c * BTree.get apT (inf.1 + d)),
                  Fin.sum_univ_eq_sum_range (fun b => if inf.1 ≤ b then tapWt (b - inf.1) c * dotList (BTree.get axT b) (BTree.get uColT p) else 0),
                  ← Finset.sum_filter]
              refine Finset.sum_bij (fun d _ => inf.1 + d) ?_ ?_ ?_ ?_
              · intro d hd; simp only [Finset.mem_range, Finset.mem_filter] at hd ⊢; omega
              · intro d1 _ d2 _ h; omega
              · intro b hb; simp only [Finset.mem_filter, Finset.mem_range] at hb
                exact ⟨b - inf.1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro d hd
                have hd10 : d < 10 - inf.1 := Finset.mem_range.mp hd
                simp only [Nat.add_sub_cancel_left]
                rw [htap ⟨d, by omega⟩ ⟨c, hc20⟩, hapGet (inf.1 + d) (by omega)]
            · rfl
          · refine Finset.sum_subset hsub ?_
            intro c hc20 hcnot
            simp only [Finset.mem_range, not_lt] at hc20 hcnot
            have hge : 2 * (10 - inf.1) ≤ c := by omega
            split_ifs
            · apply Finset.sum_eq_zero; intro b _
              split_ifs with hle
              · have hb10 : b.val < 10 := b.isLt
                rw [tapWt_eq_zero_of_ge (by omega), zero_mul]
              · rfl
            · rfl)
    o0 tAA hs
  refine ⟨t0, ho0, fun hwf0 => ?_⟩
  obtain ⟨hwfAA, hgetAA⟩ := hfold hwf0
  exact ⟨hwfAA, fun j => by rw [hgetAA j, Finset.sum_range]⟩

theorem scatterAH_spec (m : ℕ) {cols : ℕ} {lutT : BTree ℕ} {kxT tapT : BTree (BTree ℤ)}
    {infoT : BTree ColInfo} {uColT : BTree (List ℤ)}
    {o0 : Option (BTree ℤ)} {tAH : BTree ℤ}
    (hkx : ∀ a b : Fin 10, BTree.get (BTree.get kxT a.val) b.val = kxVal m a.val b.val)
    (htap : ∀ d : Fin 10, ∀ c : Fin 20, BTree.get (BTree.get tapT d.val) c.val = tapWt d.val c.val)
    (hbin : ∀ p : Fin cols, (BTree.get infoT p.val).1 < 10)
    (hs : scatterAH cols (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT kxT tapT infoT uColT o0 = some tAH) :
    ∃ t0, o0 = some t0 ∧ (BTree.WF 11 t0 →
      BTree.WF 11 tAH ∧
      ∀ j : N4, BTree.get tAH j.val = BTree.get t0 j.val +
        ∑ p : Fin cols, ∑ q : Fin cols,
          let infP := BTree.get infoT p.val
          let infQ := BTree.get infoT q.val
          if infP.2.1 = true ∧ infQ.2.1 = false then
            let g := dotList (BTree.get uColT p.val) (BTree.get uColT q.val)
            (if index4 (infP.2.2.2.1 ++ infQ.2.2.2.1) = j then kxVal m infP.1 infQ.1 * g else 0) +
            (if infP.1 ≤ infQ.1 then
              ∑ c : Fin 20, if index4 (c.val :: (infP.2.2.2.1 ++ infQ.2.2.2.1)) = j then
                tapWt (infQ.1 - infP.1) c.val * g else 0
             else 0)
          else 0) := by
  unfold scatterAH at hs
  simp only [forceInt_eq] at hs
  set cacheT := BTree.ofList [] 11 Frontier580WordCache.cache.toList
  obtain ⟨t0, ho0, hfoldP⟩ := foldl_range_tree cols
    (fun p t =>
      let infP := BTree.get infoT p
      if !infP.2.1 then some t else
      let ap := infP.1; let wp := infP.2.2.2.1; let uColP := BTree.get uColT p
      let kap := BTree.get kxT ap
      (List.range cols).foldl (fun accQ q => accQ.bind fun tQ =>
        let infQ := BTree.get infoT q
        if infQ.2.1 then some tQ else
        let aq := infQ.1; let wq := infQ.2.2.2.1
        let g := dotList uColP (BTree.get uColT q)
        if g == 0 then some tQ else
        let wBoth := wp ++ wq
        let o1 := scatterWord cacheT lutT wBoth (BTree.get kap aq * g) tQ
        if decide (ap ≤ aq) then
          let tapD := BTree.get tapT (aq - ap)
          (List.range (min 20 (2 * (aq - ap + 1)))).foldl (fun accC c => accC.bind fun tC =>
            let tc := BTree.get tapD c
            if tc == 0 then some tC else
            scatterWord cacheT lutT (c :: wBoth) (tc * g) tC) o1
        else o1) (some t))
    (fun p j => ∑ q : Fin cols,
      let infP := BTree.get infoT p
      let infQ := BTree.get infoT q.val
      if infP.2.1 = true ∧ infQ.2.1 = false then
        let g := dotList (BTree.get uColT p) (BTree.get uColT q.val)
        (if index4 (infP.2.2.2.1 ++ infQ.2.2.2.1) = j then kxVal m infP.1 infQ.1 * g else 0) +
        (if infP.1 ≤ infQ.1 then
          ∑ c : Fin 20, if index4 (c.val :: (infP.2.2.2.1 ++ infQ.2.2.2.1)) = j then
            tapWt (infQ.1 - infP.1) c.val * g else 0
         else 0)
      else 0)
    (fun p hp t t' hwf hst => by
      try dsimp only at hst ⊢
      set infP := BTree.get infoT p
      cases hantP : infP.2.1
      · simp only [hantP, Bool.not_false, ite_true, Option.some.injEq, Bool.false_eq_true, false_and, ite_false, Finset.sum_const_zero] at hst ⊢
        subst hst
        exact ⟨hwf, fun _ => by simp⟩
      · simp only [hantP, Bool.not_true, Bool.false_eq_true, ite_false, true_and] at hst ⊢
        have hap10 : infP.1 < 10 := hbin ⟨p, hp⟩
        obtain ⟨tInit, hoInit, hfoldQ⟩ := foldl_range_tree cols
          (fun q tQ =>
            let infQ := BTree.get infoT q
            if infQ.2.1 then some tQ else
            let aq := infQ.1; let wq := infQ.2.2.2.1
            let g := dotList (BTree.get uColT p) (BTree.get uColT q)
            if g == 0 then some tQ else
            let wBoth := infP.2.2.2.1 ++ wq
            let o1 := scatterWord cacheT lutT wBoth (BTree.get (BTree.get kxT infP.1) aq * g) tQ
            if decide (infP.1 ≤ aq) then
              let tapD := BTree.get tapT (aq - infP.1)
              (List.range (min 20 (2 * (aq - infP.1 + 1)))).foldl (fun accC c => accC.bind fun tC =>
                let tc := BTree.get tapD c
                if tc == 0 then some tC else
                scatterWord cacheT lutT (c :: wBoth) (tc * g) tC) o1
            else o1)
          (fun q j =>
            let infQ := BTree.get infoT q
            if infQ.2.1 = false then
              let g := dotList (BTree.get uColT p) (BTree.get uColT q)
              (if index4 (infP.2.2.2.1 ++ infQ.2.2.2.1) = j then kxVal m infP.1 infQ.1 * g else 0) +
              (if infP.1 ≤ infQ.1 then
                ∑ c : Fin 20, if index4 (c.val :: (infP.2.2.2.1 ++ infQ.2.2.2.1)) = j then
                  tapWt (infQ.1 - infP.1) c.val * g else 0
               else 0)
            else 0)
          (fun q hq tQ tQ' hwfQ hsQ => by
            try dsimp only at hsQ ⊢
            set infQ := BTree.get infoT q
            cases hantQ : infQ.2.1
            · simp only [hantQ, Bool.false_eq_true, ite_false, ite_true] at hsQ ⊢
              have haq10 : infQ.1 < 10 := hbin ⟨q, hq⟩
              set wBoth := infP.2.2.2.1 ++ infQ.2.2.2.1
              set g := dotList (BTree.get uColT p) (BTree.get uColT q)
              by_cases hg0 : (g == 0) = true
              · have hg : g = 0 := beq_iff_eq.mp hg0
                simp only [hg0, ite_true, Option.some.injEq] at hsQ
                subst hsQ
                exact ⟨hwfQ, fun _ => by simp [hg]⟩
              · simp only [hg0, Bool.false_eq_true, ite_false] at hsQ
                by_cases hle : infP.1 ≤ infQ.1
                · have hdec : decide (infP.1 ≤ infQ.1) = true := decide_eq_true hle
                  simp only [hdec, ite_true] at hsQ
                  obtain ⟨t1, ho1, hfoldC⟩ := foldl_range_tree (min 20 (2 * (infQ.1 - infP.1 + 1)))
                    (fun c tC =>
                      let tc := BTree.get (BTree.get tapT (infQ.1 - infP.1)) c
                      if tc == 0 then some tC else
                      scatterWord cacheT lutT (c :: wBoth) (tc * g) tC)
                    (fun c j => if index4 (c :: wBoth) = j then BTree.get (BTree.get tapT (infQ.1 - infP.1)) c * g else 0)
                    (fun c _ tC tC' hwfC hsC => by
                      try dsimp only at hsC ⊢
                      set tc := BTree.get (BTree.get tapT (infQ.1 - infP.1)) c
                      by_cases htc0 : (tc == 0) = true
                      · have htc : tc = 0 := beq_iff_eq.mp htc0
                        simp only [htc0, ite_true, Option.some.injEq] at hsC
                        subst hsC
                        exact ⟨hwfC, fun _ => by simp [htc]⟩
                      · simp only [htc0, Bool.false_eq_true, ite_false] at hsC
                        exact scatterWord_spec hwfC hsC)
                    _ tQ' hsQ
                  have hs1 := scatterWord_spec hwfQ ho1
                  obtain ⟨hwfQ', hgetQ'⟩ := hfoldC hs1.1
                  refine ⟨hwfQ', fun j => ?_⟩
                  simp only [hle, ite_true]
                  rw [hgetQ' j, hs1.2 j, hkx ⟨infP.1, hap10⟩ ⟨infQ.1, haq10⟩, add_assoc]
                  congr 1; congr 1
                  rw [Fin.sum_univ_eq_sum_range (fun c => if index4 (c :: wBoth) = j then tapWt (infQ.1 - infP.1) c * g else 0)]
                  have hsub : Finset.range (min 20 (2 * (infQ.1 - infP.1 + 1))) ⊆ Finset.range 20 :=
                    Finset.range_mono (Nat.min_le_left _ _)
                  trans (∑ c ∈ Finset.range (min 20 (2 * (infQ.1 - infP.1 + 1))),
                      if index4 (c :: wBoth) = j then tapWt (infQ.1 - infP.1) c * g else 0)
                  · apply Finset.sum_congr rfl; intro c hc
                    have hc20 : c < 20 := Finset.mem_range.mp (hsub hc)
                    rw [htap ⟨infQ.1 - infP.1, by omega⟩ ⟨c, hc20⟩]
                  · refine Finset.sum_subset hsub ?_
                    intro c hc20 hcnot
                    simp only [Finset.mem_range, not_lt] at hc20 hcnot
                    split_ifs
                    · rw [tapWt_eq_zero_of_ge (by omega), zero_mul]
                    · rfl
                · have hdec : decide (infP.1 ≤ infQ.1) = false := decide_eq_false hle
                  simp only [hdec, Bool.false_eq_true, ite_false] at hsQ
                  have hs1 := scatterWord_spec hwfQ hsQ
                  refine ⟨hs1.1, fun j => ?_⟩
                  simp only [hle, ite_false]
                  rw [hs1.2 j, hkx ⟨infP.1, hap10⟩ ⟨infQ.1, haq10⟩, add_zero]
            · simp only [hantQ, ite_true, Option.some.injEq, Bool.true_eq_false, ite_false] at hsQ ⊢
              subst hsQ
              exact ⟨hwfQ, fun _ => by simp⟩)
          (some t) t' hst
        obtain rfl := Option.some.inj hoInit
        obtain ⟨hwf', hget'⟩ := hfoldQ hwf
        exact ⟨hwf', fun j => by rw [hget' j, Finset.sum_range]⟩)
    o0 tAH hs
  refine ⟨t0, ho0, fun hwf0 => ?_⟩
  obtain ⟨hwfAH, hgetAH⟩ := hfoldP hwf0
  exact ⟨hwfAH, fun j => by rw [hgetAH j, Finset.sum_range]⟩

end FrontierPriceLF4
