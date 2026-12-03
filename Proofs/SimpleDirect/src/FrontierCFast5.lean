/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Assembly of `cm146` (`DET146 x W = 580`) from decoupled `shTabLit4` and `c5B0..8` shards. -/
import FrontierCFast5Data
import FrontierCFast5_Sh
import FrontierCFast5_B0
import FrontierCFast5_B1
import FrontierCFast5_B2
import FrontierCFast5_B3
import FrontierCFast5_B4
import FrontierCFast5_B5
import FrontierCFast5_B6
import FrontierCFast5_B7
import FrontierCFast5_B8
namespace FrontierCFast5
open FrontierMixedTable FrontierSplitPrice Frontier318Linear
open Frontier318Product FrontierCLeftAssemble FrontierCLeftMany FrontierTruncPacked4
open Frontier580 Frontier580Finite5 Frontier580ProductHelper Frontier580Right4

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

private theorem drop_row_toList (tab : Rows) (start s : ℕ) (hlo : start ≤ s) :
    ((tab.toList.drop start)[s - start]?.getD #[]).toList = (row tab s).toList := by
  simp [row, List.getElem?_drop, show start + (s - start) = s by omega, Array.getElem?_toList]

private theorem shTreeOf_lookup (shTab : Rows) (hsize : shTab.size = 214) (s : ℕ) (hs : s < 214) :
    BTree.get (mkShTreeOf shTab) s = BTree.ofList 0 8 (row shTab s).toList := by
  have h8 : s < 2 ^ 8 := by omega
  have hsz : s < shTab.toList.length := by simp [hsize, hs]
  have hsa : s < shTab.size := by simpa using hsz
  unfold mkShTreeOf
  rw [BTree.get_ofList _ 8 _ s h8, List.getElem?_map, List.getElem?_eq_getElem hsz, Option.map_some, Option.getD_some]
  simp [row, Array.getElem?_eq_getElem hsa]

private theorem drop_read_eq (tab : Rows) (start : ℕ) (i : K146) (j : W4) (hlo : start ≤ i.val) :
    (((tab.toList.drop start)[i.val - start]?).getD #[])[j.val]?.getD 0 =
      FortyBoxArray.read tab i j := by
  change _ = FortyBoxRitzInt.get tab i.val j.val
  simp [FortyBoxRitzInt.get, List.getElem?_drop, show start + (i.val - start) = i.val by omega, Array.getElem?_toList]

theorem sh4_spec (s : ℕ) (hs : s < 214) :
    evalGroups (truncMany tden4) (aliveWord4 s) (groupsLit.toList.map decodeGroup) =
      (true, (row shTabLit4 s).toList) := by
  have hgen : ∀ (start len : ℕ), checkShBatch4 start len = true → start ≤ s → s < start + len →
      evalGroups (truncMany tden4) (aliveWord4 s) (groupsLit.toList.map decodeGroup) =
        (true, (row shTabLit4 s).toList) := by
    intro start len hok hlo hhi
    rw [checkShBatch4, checkShBatchWith4_eq] at hok
    have h := checkShSlice4_get (mkTCtx4 ()) (mkCacheTree4 ()) (mkAliveIdxs4 ())
      (groupsLit.toList.map decodeGroup) start (shTabLit4.toList.drop start) len (s - start) hok (by omega)
    rw [truncManyFast4_eq, show start + (s - start) = s by omega, aliveTree4_lookup s hs, drop_row_toList shTabLit4 start s hlo] at h
    exact h
  by_cases h1 : s < 36
  · exact hgen 0 36 FrontierCFast5_Sh.sh4B0 (by omega) h1
  · by_cases h2 : s < 72
    · exact hgen 36 36 FrontierCFast5_Sh.sh4B1 (by omega) h2
    · by_cases h3 : s < 108
      · exact hgen 72 36 FrontierCFast5_Sh.sh4B2 (by omega) h3
      · by_cases h4 : s < 144
        · exact hgen 108 36 FrontierCFast5_Sh.sh4B3 (by omega) h4
        · by_cases h5 : s < 180
          · exact hgen 144 36 FrontierCFast5_Sh.sh4B4 (by omega) h5
          · exact hgen 180 34 FrontierCFast5_Sh.sh4B5 (by omega) (by omega)

private theorem list_sum_mul_const (k : ℚ) (xs : List ℚ) :
    (xs.map (fun x => k * x)).sum = k * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem sharedOf_scale (k : ℚ) (T_q : List WP → ℕ → ℚ) (w : List ℕ) (j : ℕ) (ms : List ℕ) :
    FrontierCubature.sharedOf (fun p j' => k * T_q p j') w j ms =
      k * FrontierCubature.sharedOf T_q w j ms := by
  unfold FrontierCubature.sharedOf
  match ms with
  | [] => rfl
  | [a] =>
    rw [← list_sum_mul_const, List.map_map]; rfl
  | [a, b] =>
    rw [← list_sum_mul_const, List.map_map]
    dsimp only [Function.comp_def]
    apply congrArg List.sum; apply List.map_congr_left; intro i _
    rw [← list_sum_mul_const, List.map_map]
    dsimp only [Function.comp_def]
    apply congrArg List.sum; apply List.map_congr_left; intro r _
    split_ifs <;> ring
  | _ :: _ :: _ :: _ => simp

private theorem rawLeft_scale (k : ℚ) (r : List ℕ × ℕ) (w : List ℕ) :
    rawLeft (fun p j => k * FrontierMixedTable.trunc p j) r w =
      (k * (rawLeft FrontierMixedTable.trunc r w).1,
       k * (rawLeft FrontierMixedTable.trunc r w).2.1,
       k * (rawLeft FrontierMixedTable.trunc r w).2.2) := by
  unfold rawLeft leftOf
  have hs : FrontierCubature.sharedOf (fun p j => k * FrontierMixedTable.trunc p j) w =
      fun j ms => k * FrontierCubature.sharedOf FrontierMixedTable.trunc w j ms := by
    funext j ms; exact sharedOf_scale k FrontierMixedTable.trunc w j ms
  rw [hs]
  rcases r.1 with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> dsimp only <;> refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))


theorem alive_rat_fast4 (s : ℕ) (hs : s < 214) (i : Fin 146) :
    let shS := BTree.ofList 0 8 (row shTabLit4 s).toList
    let L := evalRowLeftAt4 (row FrontierCLeftAssemble.wLit i.val) (row slotIdxManyLit i.val) shS
    let q := rawLeft FrontierMixedTable.trunc (FrontierDetectors.row i) (aliveWord4 s)
    ((L.1 : ℚ) = (lden4 : ℚ) * q.1) ∧
    ((L.2.1 : ℚ) = (lden4 : ℚ) * q.2.1) ∧
    ((L.2.2 : ℚ) = (lden4 : ℚ) * q.2.2) := by
  have hev := sh4_spec s hs
  have hok : (assembleWordMany (truncMany tden4) (aliveWord4 s)).1 = true := by
    unfold assembleWordMany; rw [hev]
  have hM : ∀ p js, (truncMany tden4 p js).1 = true →
      (truncMany tden4 p js).2.map (fun z : ℤ => (z : ℚ)) =
        js.map (fun j => (FrontierCLeftAssemble.tden : ℚ) * ((75600 : ℚ) * FrontierMixedTable.trunc p j)) := by
    intro p js hp
    rw [truncMany_spec tden4 p js hp]
    apply List.map_congr_left; intro j _
    rw [tden4_eq]; ring
  have hasm := assembleWordMany_spec (truncMany tden4)
    (fun p j => (75600 : ℚ) * FrontierMixedTable.trunc p j) hM (aliveWord4 s) hok i
  have hvals : (assembleWordMany (truncMany tden4) (aliveWord4 s)).2 =
      assembleRowsList (row shTabLit4 s) FrontierCLeftAssemble.wLit.toList slotIdxManyLit.toList := by
    unfold assembleWordMany; rw [hev]
  dsimp only at hasm ⊢
  rw [hvals, rawLeft_scale 75600 (FrontierDetectors.row i) (aliveWord4 s)] at hasm
  have hi_w : i.val < FrontierCLeftAssemble.wLit.toList.length := by simp [wLit_size, i.isLt]
  have hlen_ws : FrontierCLeftAssemble.wLit.toList.length = slotIdxManyLit.toList.length := by
    simp [wLit_size, slotIdxMany_size]
  have hag := assembleRowsList_get (row shTabLit4 s)
    FrontierCLeftAssemble.wLit.toList slotIdxManyLit.toList i.val hi_w hlen_ws
  have hrw_eq : (FrontierCLeftAssemble.wLit.toList[i.val]?).getD #[] = row FrontierCLeftAssemble.wLit i.val := by
    simp [row]
  have hsi_eq : (slotIdxManyLit.toList[i.val]?).getD #[] = row slotIdxManyLit i.val := by
    simp [row]
  dsimp only at hag
  rw [hrw_eq, hsi_eq] at hag
  have hg_eq : ∀ t < 7,
      BTree.get (BTree.ofList 0 8 (row shTabLit4 s).toList) (item (row slotIdxManyLit i.val) t).toNat =
        ((row shTabLit4 s)[(item (row slotIdxManyLit i.val) t).toNat]?).getD 0 := by
    intro t ht
    have hlt256 : (item (row slotIdxManyLit i.val) t).toNat < 2 ^ 8 := by
      have h1 := List.all_eq_true.mp FrontierCFast5_Sh.slotIdx_lt_sh4 i.val (List.mem_range.mpr i.isLt)
      exact of_decide_eq_true (List.all_eq_true.mp h1 t (List.mem_range.mpr ht))
    rw [BTree.get_ofList 0 8 _ _ hlt256, Array.getElem?_toList]
  unfold evalRowLeftAt4
  have hIntAdd : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  simp only [mulZFast_eq, btreeGetFast_eq, hIntAdd, hg_eq 0 (by omega), hg_eq 1 (by omega), hg_eq 2 (by omega),
    hg_eq 3 (by omega), hg_eq 4 (by omega), hg_eq 5 (by omega), hg_eq 6 (by omega)]
  rw [← hag.1, ← hag.2.1, ← hag.2.2, lden4_eq]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hasm.1
  · linear_combination hasm.2.1
  · linear_combination hasm.2.2

private theorem shTree4_lookup (s : ℕ) (hs : s < 214) :
    BTree.get (mkShTree4 ()) s = BTree.ofList 0 8 (row shTabLit4 s).toList :=
  shTreeOf_lookup shTabLit4 FrontierCFast5_Sh.shTab4_size s hs

theorem evalSplitsFast4_rat (i : Fin 146)
    (rowLT rT : BTree (ℤ × ℤ × ℤ))
    (hrowLT : ∀ s < 214, BTree.get rowLT s =
      evalRowLeftAt4 (row FrontierCLeftAssemble.wLit i.val) (row slotIdxManyLit i.val)
        (BTree.ofList 0 8 (row shTabLit4 s).toList))
    (hrT : ∀ v < 580, BTree.get rT v = (r0_4 v, r1_4 v, r2_4 v))
    (ss : List (List ℕ × List ℕ)) :
    ∀ xs : List ℤ, checkSplitList4 xs ss = true →
      ((evalSplitsFast4 rowLT rT xs : ℤ) : ℚ) =
        (rden4_right : ℚ) * (lden4 : ℚ) *
          (ss.map fun s => (-1 : ℚ) ^ s.1.length *
            FrontierMixedTable.part (FrontierDetectors.row i).1 (FrontierDetectors.row i).2 s.1 s.2).sum := by
  induction ss with
  | nil =>
    intro xs hchk
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩ <;> simp [checkSplitList4, evalSplitsFast4] at hchk ⊢
  | cons p ss ih =>
    rcases p with ⟨l, r⟩
    intro xs hchk
    rcases xs with _ | ⟨sgn, _ | ⟨sl, _ | ⟨v, xs⟩⟩⟩
    · simp [checkSplitList4] at hchk
    · simp [checkSplitList4] at hchk
    · simp [checkSplitList4] at hchk
    · simp only [checkSplitList4, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hsgn, _, hvlt, hvr, hsl⟩, hrest⟩ := hchk
      have ih_eq := ih xs hrest
      simp only [evalSplitsFast4, btreeGetFast_eq, List.map_cons, List.sum_cons, mul_add]
      cases sl with
      | negSucc m =>
        have hneg : Int.negSucc m < 0 := Int.negSucc_lt_zero m
        rw [if_pos hneg] at hsl
        dsimp only
        rw [ih_eq, FrontierSplitPrice.actual (FrontierDetectors.row i) l r,
          FrontierCDeadWords.rawLeft_dead i l hsl]
        simp [contract]
      | ofNat slNat =>
        have hneg : ¬ ((Int.ofNat slNat : ℤ) < 0) := Int.not_lt.mpr (Int.natCast_nonneg slNat)
        rw [if_neg hneg] at hsl
        change slNat < 214 ∧ aliveWord4 slNat = l at hsl
        dsimp only
        obtain ⟨hsllt, halive⟩ := hsl
        have hr := right4_spec ⟨v.toNat, hvlt⟩
        have hveq : FrontierWords.indexedWord4 ⟨v.toNat, hvlt⟩ = r :=
          (Frontier580WordCache.entry ⟨v.toNat, hvlt⟩).symm.trans hvr
        rw [hveq] at hr
        have hrt := hrT v.toNat hvlt
        have hlt_s := hrowLT slNat hsllt
        have hl := alive_rat_fast4 slNat hsllt i
        dsimp only at hl
        rw [halive] at hl
        rw [hrt, hlt_s]
        dsimp only
        have hIntAdd : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
        have hIntMul : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
        simp only [mulZFast_eq, hIntAdd, hIntMul]
        push_cast
        rw [ih_eq, hsgn, hr.1, hr.2.1, hr.2.2, hl.1, hl.2.1, hl.2.2,
          FrontierSplitPrice.actual (FrontierDetectors.row i) l r]
        unfold contract
        ring

private theorem buildRowLT4_lookup (i : K146) (s : ℕ) (hs : s < 214) :
    BTree.get (buildRowLT4 (row FrontierCLeftAssemble.wLit i.val) (row slotIdxManyLit i.val)
      (BTree.get (mkShTree4 ()))) s =
    evalRowLeftAt4 (row FrontierCLeftAssemble.wLit i.val) (row slotIdxManyLit i.val)
      (BTree.ofList 0 8 (row shTabLit4 s).toList) := by
  have h8 : s < 2 ^ 8 := by omega
  have h214 : s < (List.range 214).length := by simp [hs]
  unfold buildRowLT4
  rw [BTree.get_ofList _ 8 _ s h8, List.getElem?_map, List.getElem?_eq_getElem h214,
      List.getElem_range, Option.map_some, Option.getD_some, shTree4_lookup s hs]

private theorem slice_congr (mkRow : Array ℤ → Array ℤ → BTree (ℤ × ℤ × ℤ)) (rT : BTree (ℤ × ℤ × ℤ))
    {c1 c2 : ℤ} {w1 w2 s1 s2 : Array ℤ} {sp1 sp2 : List ℤ}
    (hc : c1 = c2) (hw : w1 = w2) (hs : s1 = s2) (hsp : sp1 = sp2)
    (h : scaleM4 * c1 = evalSplitsFast4 (mkRow w1 s1) rT sp1) :
    scaleM4 * c2 = evalSplitsFast4 (mkRow w2 s2) rT sp2 := by
  subst hc hw hs hsp; exact h

private theorem unwrap_batch_eq {mkRow : Array ℤ → Array ℤ → BTree (ℤ × ℤ × ℤ)}
    {rT : BTree (ℤ × ℤ × ℤ)} {spRows : List (List ℤ)}
    {cs rws sis : List (Array ℤ)} {len : ℕ} {b : Bool}
    (heq : b = checkCRowSlice4 mkRow rT spRows cs rws sis len)
    (hb : b = true) :
    checkCRowSlice4 mkRow rT spRows cs rws sis len = true :=
  heq.symm.trans hb


private theorem cRow146_cell_eq (i : K146) (j : W4) :
    scaleM4 * FortyBoxArray.read cLit146 i j =
      evalSplitsFast4
        (buildRowLT4 (row FrontierCLeftAssemble.wLit i.val) (row slotIdxManyLit i.val)
          (BTree.get (mkShTree4 ())))
        (mkRightTree4 ()) (row splitTableLit4 j.val).toList := by
  have hj : j.val < (splitTableLit4.toList.map Array.toList).length := by
    simp [splitTable4_size, j.isLt]
  have hsp : ((splitTableLit4.toList.map Array.toList)[j.val]?).getD [] = (row splitTableLit4 j.val).toList := by
    simp only [List.getElem?_map, row, Array.getElem?_toList]
    cases splitTableLit4[j.val]? <;> rfl
  have hgen : ∀ (start len : ℕ), checkCBatch5 start len = true → start ≤ i.val → i.val < start + len →
      scaleM4 * FortyBoxArray.read cLit146 i j =
        evalSplitsFast4
          (buildRowLT4 (row FrontierCLeftAssemble.wLit i.val) (row slotIdxManyLit i.val)
            (BTree.get (mkShTree4 ())))
          (mkRightTree4 ()) (row splitTableLit4 j.val).toList := by
    intro start len hok hlo hhi
    have hok' := unwrap_batch_eq (checkCBatchWith4_eq shTabLit4 splitTableLit4 cLit146 start len) hok
    have hc := checkCRowSlice4_get (fun rw si => buildRowLT4 rw si (BTree.get (mkShTree4 ()))) (mkRightTree4 ())
      (splitTableLit4.toList.map Array.toList) len
      (cLit146.toList.drop start) (FrontierCLeftAssemble.wLit.toList.drop start)
      (slotIdxManyLit.toList.drop start) (i.val - start) j.val hok' (by omega) hj
    have hread := drop_read_eq cLit146 start i j hlo
    have hrw : ((FrontierCLeftAssemble.wLit.toList.drop start)[i.val - start]?).getD #[] =
        row FrontierCLeftAssemble.wLit i.val := by
      simp [row, List.getElem?_drop, show start + (i.val - start) = i.val by omega, Array.getElem?_toList]
    have hsi : ((slotIdxManyLit.toList.drop start)[i.val - start]?).getD #[] =
        row slotIdxManyLit i.val := by
      simp [row, List.getElem?_drop, show start + (i.val - start) = i.val by omega, Array.getElem?_toList]
    exact slice_congr (fun rw si => buildRowLT4 rw si (BTree.get (mkShTree4 ()))) (mkRightTree4 ())
      hread hrw hsi hsp hc
  by_cases h1 : i.val < 17
  · exact hgen 0 17 FrontierCFast5_B0.c5B0 (by omega) h1
  · by_cases h2 : i.val < 34
    · exact hgen 17 17 FrontierCFast5_B1.c5B1 (by omega) h2
    · by_cases h3 : i.val < 50
      · exact hgen 34 16 FrontierCFast5_B2.c5B2 (by omega) h3
      · by_cases h4 : i.val < 66
        · exact hgen 50 16 FrontierCFast5_B3.c5B3 (by omega) h4
        · by_cases h5 : i.val < 82
          · exact hgen 66 16 FrontierCFast5_B4.c5B4 (by omega) h5
          · by_cases h6 : i.val < 98
            · exact hgen 82 16 FrontierCFast5_B5.c5B5 (by omega) h6
            · by_cases h7 : i.val < 114
              · exact hgen 98 16 FrontierCFast5_B6.c5B6 (by omega) h7
              · by_cases h8 : i.val < 130
                · exact hgen 114 16 FrontierCFast5_B7.c5B7 (by omega) h8
                · exact hgen 130 16 FrontierCFast5_B8.c5B8 (by omega) (by have := i.isLt; omega)

theorem cm146 (i : K146) (j : W4) :
    ((FortyBoxArray.read cLit146 i j : ℤ) : ℚ) =
      (cden4 : ℚ) * mixedAt4 i j := by
  have hcell := cRow146_cell_eq i j
  have hsp := List.all_eq_true.mp splitsAll4_ok j.val (List.mem_range.mpr j.isLt)
  rw [Frontier580WordCache.entry j] at hsp
  have hcast : ((scaleM4 * FortyBoxArray.read cLit146 i j : ℤ) : ℚ) =
      (rden4_right : ℚ) * (lden4 : ℚ) *
        ((splits (FrontierWords.indexedWord4 j)).map fun s => (-1 : ℚ) ^ s.1.length *
          FrontierMixedTable.part (FrontierDetectors.row i).1 (FrontierDetectors.row i).2 s.1 s.2).sum :=
    (congrArg Int.cast hcell).trans
      (evalSplitsFast4_rat i _ _ (buildRowLT4_lookup i) rightTree4_lookup
        (splits (FrontierWords.indexedWord4 j)) _ hsp)
  have hmix : ((splits (FrontierWords.indexedWord4 j)).map fun s => (-1 : ℚ) ^ s.1.length *
      FrontierMixedTable.part (FrontierDetectors.row i).1 (FrontierDetectors.row i).2 s.1 s.2).sum =
      mixedAt4 i j := rfl
  rw [hmix, scaleM4_eq] at hcast
  push_cast at hcast
  rw [mul_assoc] at hcast
  exact mul_left_cancel₀ (by norm_num [scaleM4] : (scaleM4 : ℚ) ≠ 0) hcast

#print axioms cm146
end
end FrontierCFast5
