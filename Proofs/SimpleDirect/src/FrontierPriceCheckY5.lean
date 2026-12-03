/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Kernel proof of `(read symY5Blocks : Matrix N4 N4 ℤ) = symInt4 (ints5 1 yBlocks5)`
   and rational scaling `symY5Blocks_eq` via direct radix-`2^144` column packing (`W = 580`). -/
import FrontierCheckLF5_0
import FrontierCheckLF5_1
import FrontierCheckLF5_2
import FrontierCheckLF5_3
import FrontierCheckLF5_4
import FrontierCheckLF5_5
import FrontierCheckLF5_6
import FrontierCheckLF5_7
import FrontierCheckLF5_8
import FrontierCheckLF5_9
import FrontierCheckPPT5_Y1
import FrontierCheckPPT5_Y2
import FrontierCheckPPT5_Y3
import FrontierCheckPPT5_Y4
import FrontierCheckPPT5_Y5
import FrontierCheckVB5_1
import FrontierCheckVB5_2
import FrontierCheckVB5_3
import FrontierCheckVB5_4
import FrontierCheckVB5_5
import Frontier580ProductHelper
import FrontierPriceTrialY5
import FrontierPricePPT4
namespace FrontierPriceCheckY5
open Frontier580 Frontier580Finite5 Frontier580Structural Frontier580Character
open Frontier580ProductHelper FrontierPriceVB4 FrontierPricePPT4 FrontierPriceTrial5
open Frontier318Linear (row item scalar)
open FortyBoxArray (read)
open BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private noncomputable def blockCols : List (Block5 × Array ℤ) := [
  (.std ⟨.lf4 (some 1), Frontier580Data5.u_FHLF2_1_Y⟩, FrontierCheckLF5_0.blk_FHLF2_1_Y.col),
  (.std ⟨.lf4 (some 2), Frontier580Data5.u_FHLF2_2_Y⟩, FrontierCheckLF5_1.blk_FHLF2_2_Y.col),
  (.std ⟨.lf4 (some 3), Frontier580Data5.u_FHLF2_3_Y⟩, FrontierCheckLF5_2.blk_FHLF2_3_Y.col),
  (.std ⟨.lf4 (some 4), Frontier580Data5.u_FHLF2_4_Y⟩, FrontierCheckLF5_3.blk_FHLF2_4_Y.col),
  (.std ⟨.lf4 (some 5), Frontier580Data5.u_FHLF2_5_Y⟩, FrontierCheckLF5_4.blk_FHLF2_5_Y.col),
  (.std ⟨.lf4 (some 6), Frontier580Data5.u_FHLF2_6_Y⟩, FrontierCheckLF5_5.blk_FHLF2_6_Y.col),
  (.std ⟨.lf4 (some 7), Frontier580Data5.u_FHLF2_7_Y⟩, FrontierCheckLF5_6.blk_FHLF2_7_Y.col),
  (.std ⟨.lf4 (some 8), Frontier580Data5.u_FHLF2_8_Y⟩, FrontierCheckLF5_7.blk_FHLF2_8_Y.col),
  (.std ⟨.lf4 (some 9), Frontier580Data5.u_FHLF2_9_Y⟩, FrontierCheckLF5_8.blk_FHLF2_9_Y.col),
  (.std ⟨.lf4 none, Frontier580Data5.u_LF3_Y⟩, FrontierCheckLF5_9.blk_LF3_Y.col),
  (.ppt 1 Frontier580Data5.u_PPTFHLF_1_Y, FrontierCheckPPT5_Y1.blk_PPTFHLF_1_Y.col),
  (.ppt 2 Frontier580Data5.u_PPTFHLF_2_Y, FrontierCheckPPT5_Y2.blk_PPTFHLF_2_Y.col),
  (.ppt 3 Frontier580Data5.u_PPTFHLF_3_Y, FrontierCheckPPT5_Y3.blk_PPTFHLF_3_Y.col),
  (.ppt 4 Frontier580Data5.u_PPTFHLF_4_Y, FrontierCheckPPT5_Y4.blk_PPTFHLF_4_Y.col),
  (.ppt 5 Frontier580Data5.u_PPTFHLF_5_Y, FrontierCheckPPT5_Y5.blk_PPTFHLF_5_Y.col),
  (.std ⟨.cut4 1, Frontier580Data5.u_VB4_1_Y⟩, FrontierCheckVB5_1.blk_VB4_1_Y.col),
  (.std ⟨.cut4 2, Frontier580Data5.u_VB4_2_Y⟩, FrontierCheckVB5_2.blk_VB4_2_Y.col),
  (.std ⟨.cut4 3, Frontier580Data5.u_VB4_3_Y⟩, FrontierCheckVB5_3.blk_VB4_3_Y.col),
  (.std ⟨.cut4 4, Frontier580Data5.u_VB4_4_Y⟩, FrontierCheckVB5_4.blk_VB4_4_Y.col),
  (.std ⟨.cut4 5, Frontier580Data5.u_VB4_5_Y⟩, FrontierCheckVB5_5.blk_VB4_5_Y.col)
]

private noncomputable def allCols : List (Array ℤ) := blockCols.map Prod.snd

private def AllPackOk (m : ℕ) (j : N4) : List (Block5 × Array ℤ) → Prop
  | [] => True
  | bc :: bcs =>
    (∀ w : IntBank4, packBank4 xField (iscatter5 m w bc.1) j = packBank4 xField w j + item bc.2 j.val) ∧
    AllPackOk m j bcs

private theorem pack_foldl (m : ℕ) (j : N4) :
    ∀ (bcs : List (Block5 × Array ℤ)) (v : IntBank4),
      AllPackOk m j bcs →
      packBank4 xField ((bcs.map Prod.fst).foldl (iscatter5 m) v) j =
        packBank4 xField v j + ((bcs.map Prod.snd).map (fun c => item c j.val)).sum
  | [], v, _ => by simp
  | bc :: bcs, v, ⟨h1, hrest⟩ => by
    have ih := pack_foldl m j bcs (iscatter5 m v bc.1) hrest
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    rw [ih, h1 v]
    abel

private def sumColsAux : List (Array ℤ) → List ℤ
  | [] => List.replicate 580 0
  | c :: cs => List.zipWith (· + ·) c.toList (sumColsAux cs)

private theorem sumColsAux_len : ∀ cs : List (Array ℤ), (∀ c ∈ cs, c.size = 580) →
    (sumColsAux cs).length = 580
  | [], _ => by simp [sumColsAux]
  | c :: cs, h => by
    have hc : c.size = 580 := h c (by simp)
    have ih := sumColsAux_len cs (fun x hx => h x (by simp [hx]))
    simp [sumColsAux, List.length_zipWith, ih, hc]

private theorem sumColsAux_getD : ∀ cs : List (Array ℤ), (∀ c ∈ cs, c.size = 580) → ∀ j < 580,
    (sumColsAux cs).getD j 0 = (cs.map (fun c => item c j)).sum
  | [], _, j, hj => by
    rw [sumColsAux, List.map_nil, List.sum_nil, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hj]
  | c :: cs, h, j, hj => by
    have hc : c.size = 580 := h c (by simp)
    have hcs : ∀ x ∈ cs, x.size = 580 := fun x hx => h x (by simp [hx])
    have hl := sumColsAux_len cs hcs
    have ih := sumColsAux_getD cs hcs j hj
    have h1 : j < c.toList.length := by simp [hc, hj]
    have h2 : j < (sumColsAux cs).length := by omega
    have hz : (List.zipWith (· + ·) c.toList (sumColsAux cs)).getD j 0 =
        c.toList.getD j 0 + (sumColsAux cs).getD j 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    simp only [sumColsAux, List.map_cons, List.sum_cons]
    rw [hz, ih]; simp [item, List.getD_eq_getElem?_getD]

private noncomputable def colSizesOk : Bool := allCols.all (fun c => Nat.beq c.toList.length 580)
private theorem colSizesOk_thm : colSizesOk = true := by decide +kernel

private def checkYZSlice (bnd : ℕ) (xv : List ℤ) : List (Array ℤ) → List ℤ → ℕ → Bool
  | _, _, 0 => true
  | r :: rs, s :: ss, k + 1 =>
    let lr := r.toList
    (Nat.beq lr.length 580 && lr.all (fun v => Nat.ble v.natAbs bnd) && eqIntH (2 * s) (dotListH lr xv)) &&
      checkYZSlice bnd xv rs ss k
  | _, _, _ + 1 => false

private theorem checkYZSlice_spec (bnd : ℕ) (xv : List ℤ) :
    ∀ (rs : List (Array ℤ)) (ss : List ℤ) (L k : ℕ),
      checkYZSlice bnd xv rs ss L = true → k < L →
      let lr := ((rs[k]?).getD #[]).toList
      lr.length = 580 ∧ (∀ i < 580, |(lr[i]?).getD 0| ≤ (bnd : ℤ)) ∧ 2 * (ss.getD k 0) = dotListH lr xv
  | _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | [], _, _ + 1, _, h, _ => by simp [checkYZSlice] at h
  | _ :: _, [], _ + 1, _, h, _ => by simp [checkYZSlice] at h
  | r :: _, s :: _, _ + 1, 0, h, _ => by
    simp only [checkYZSlice, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.ble_eq] at h
    refine ⟨h.1.1.1, fun i hi => ?_, eqIntH_eq h.1.2⟩
    have hi' : i < r.toList.length := h.1.1.1 ▸ hi
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_eq_getElem hi']
    rw [Int.abs_eq_natAbs]; exact_mod_cast h.1.1.2 r.toList[i] (List.getElem_mem hi')
  | _ :: rs, _ :: ss, L + 1, k + 1, h, hk => by
    simp only [checkYZSlice, Bool.and_eq_true] at h
    simpa [List.getD_cons_succ] using checkYZSlice_spec bnd xv rs ss L k h.2 (by omega)

private def strictIntList : List ℤ → StrictH (List ℤ)
  | [] => .val []
  | x :: xs =>
    match forceIntH x, strictIntList xs with
    | .val x', .val xs' => .val (x' :: xs')
    | _, _ => .dummy

private theorem strictIntList_eq : ∀ xs : List ℤ, strictIntList xs = .val xs
  | [] => rfl
  | x :: xs => by simp [strictIntList, forceIntH_eq, strictIntList_eq xs]

private def runYZBatchAux (bnd : ℕ) (xv sc : List ℤ) (rs : List (Array ℤ)) (slice : ℕ) : Bool :=
  match forceNatH bnd, strictIntList xv, strictIntList sc with
  | .val bnd', .val xv', .val sc' => checkYZSlice bnd' xv' rs sc' slice
  | _, _, _ => false

private theorem runYZBatchAux_eq (bnd : ℕ) (xv sc : List ℤ) (rs : List (Array ℤ)) (slice : ℕ) :
    runYZBatchAux bnd xv sc rs slice = checkYZSlice bnd xv rs sc slice := by
  unfold runYZBatchAux
  rw [forceNatH_eq, strictIntList_eq, strictIntList_eq]

private noncomputable def runYZBatch (start slice : ℕ) : Bool :=
  runYZBatchAux (2 ^ 141) xVec.toList ((sumColsAux allCols).drop start) (symY5Blocks.toList.drop start) slice

private theorem runYZBatch_eq (start slice : ℕ) :
    runYZBatch start slice =
      checkYZSlice (2 ^ 141) xVec.toList (symY5Blocks.toList.drop start) ((sumColsAux allCols).drop start) slice :=
  runYZBatchAux_eq _ _ _ _ _

private theorem xVecLen : Nat.beq xVec.toList.length 580 = true := by decide +kernel

private theorem yzPackB0 : runYZBatch 0 58 = true := by decide +kernel
private theorem yzPackB1 : runYZBatch 58 58 = true := by decide +kernel
private theorem yzPackB2 : runYZBatch 116 58 = true := by decide +kernel
private theorem yzPackB3 : runYZBatch 174 58 = true := by decide +kernel
private theorem yzPackB4 : runYZBatch 232 58 = true := by decide +kernel
private theorem yzPackB5 : runYZBatch 290 58 = true := by decide +kernel
private theorem yzPackB6 : runYZBatch 348 58 = true := by decide +kernel
private theorem yzPackB7 : runYZBatch 406 58 = true := by decide +kernel
private theorem yzPackB8 : runYZBatch 464 58 = true := by decide +kernel
private theorem yzPackB9 : runYZBatch 522 58 = true := by decide +kernel

private theorem rangeAbsSum_fast (r : Array ℤ) : ∀ cols : ℕ,
    ((List.range cols).map (fun p => |(r[p]?.getD 0)|)).sum = ((r.toList.take cols).map (fun v => |v|)).sum
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, rangeAbsSum_fast r n, List.take_add_one,
      List.map_append, List.sum_append]
    congr 1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [← Array.getElem?_toList]
    cases r.toList[n]? <;> simp

private def fastL1Sq (u : Rows) (cols : ℕ) : ℤ :=
  (u.toList.map (fun r => (((r.toList.take cols).map (fun v => |v|)).sum) ^ 2)).sum

private theorem rowL1Sq_fast (u : Rows) (cols : ℕ) : rowL1Sq u cols = fastL1Sq u cols := by
  simp only [rowL1Sq, fastL1Sq, rangeAbsSum_fast]

private def blockBound5 : Block5 → ℤ
  | .std ⟨.lf4 s, u⟩ => rowL1Sq u (lfColumns4 s).length * (2 ^ 56)
  | .std ⟨.cut4 s, u⟩ => rowL1Sq u (cut4Columns s).length * (2 ^ 49)
  | .ppt B u => rowL1Sq u (pptColumns B).length * (2 ^ 56)

private def fastBlockBound5 : Block5 → ℤ
  | .std ⟨.lf4 s, u⟩ => fastL1Sq u (lfColumns4 s).length * (2 ^ 56)
  | .std ⟨.cut4 s, u⟩ => fastL1Sq u (cut4Columns s).length * (2 ^ 49)
  | .ppt B u => fastL1Sq u (pptColumns B).length * (2 ^ 56)

private theorem blockBound5_eq_fast (b : Block5) : blockBound5 b = fastBlockBound5 b := by
  cases b with
  | std b =>
    rcases b with ⟨sh, u⟩
    cases sh <;> simp [blockBound5, fastBlockBound5, rowL1Sq_fast]
  | ppt B u => simp [blockBound5, fastBlockBound5, rowL1Sq_fast]

private theorem icell4_abs_step (m : ℕ) (hm : m < 3) (b : Block5) (v : IntBank4) (i j : N4) :
    |icell4 (iscatter5 m v b) i j| ≤ |icell4 v i j| + blockBound5 b := by
  cases b with
  | std b =>
    rcases b with ⟨sh, u⟩
    cases sh with
    | lf4 s => exact icell4_abs_lf m hm s u v i j
    | cut4 s => exact icell4_abs_cut m s u v i j
  | ppt B u => exact icell4_abs_ppt m hm B u v i j

private theorem icell4_abs_foldl (m : ℕ) (hm : m < 3) :
    ∀ (bs : List Block5) (v : IntBank4) (acc : ℤ) (i j : N4),
      |icell4 v i j| ≤ acc →
      |icell4 (bs.foldl (iscatter5 m) v) i j| ≤ bs.foldl (fun a b => a + blockBound5 b) acc
  | [], _, _, _, _, h => h
  | b :: bs, v, acc, i, j, h =>
    icell4_abs_foldl m hm bs (iscatter5 m v b) (acc + blockBound5 b) i j
      ((icell4_abs_step m hm b v i j).trans (add_le_add_left h (blockBound5 b)))

private theorem two_mul_le {a b c : ℤ} (h1 : a ≤ b) (h2 : 2 * b ≤ c) : 2 * a ≤ c := by omega

private def boundSum : ℤ := yBlocks5.foldl (fun a b => a + blockBound5 b) 0

private def fastBoundSum : ℤ := yBlocks5.foldl (fun a b => a + fastBlockBound5 b) 0

private theorem boundSum_eq_fast : boundSum = fastBoundSum := by
  simp only [boundSum, fastBoundSum, blockBound5_eq_fast]

private theorem fastBoundSum_ok : decide (2 * fastBoundSum ≤ (2 : ℤ) ^ 141) = true := by decide +kernel

private theorem boundSum_ok : decide (2 * boundSum ≤ (2 : ℤ) ^ 141) = true := by
  rw [boundSum_eq_fast]; exact fastBoundSum_ok

private theorem getD_drop_zero {α : Type} (l : List α) (a k : ℕ) (d : α) :
    (l.drop a).getD k d = l.getD (a + k) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem packT_eq4 (v : IntBank4) (M : Matrix N4 N4 ℤ)
    (hsym : ∀ i j, icell4 v j i = icell4 v i j)
    (hbndV : ∀ i j, |symInt4 v i j| ≤ 2 ^ 141)
    (hbndM : ∀ i j, |M i j| ≤ 2 ^ 141)
    (hpack : ∀ j : N4, 2 * packBank4 xField v j =
      ∑ i : N4, M j i * mon xField (FrontierWords.indexedWord4 i)) :
    M = symInt4 v := by
  have hT := eq_of_pack_eq v (FortyBoxArray.tab M.transpose) hsym hbndV
    (fun i j => by rw [FortyBoxArray.read_tab]; exact hbndM j i)
    (fun j => by rw [FortyBoxArray.read_tab]; exact hpack j)
  rw [FortyBoxArray.read_tab] at hT
  have h2 := congrArg Matrix.transpose hT
  rw [Matrix.transpose_transpose] at h2
  rw [h2]
  apply Matrix.ext; intro i j
  change symInt4 v j i = symInt4 v i j
  simp only [symInt4]
  ring

theorem symY5Blocks_symInt :
    (read symY5Blocks : Matrix N4 N4 ℤ) = symInt4 (ints5 1 yBlocks5) := by
  have hall (j : ℕ) (hj : j < 580) :
      let lr := ((symY5Blocks.toList[j]?).getD #[]).toList
      lr.length = 580 ∧ (∀ i < 580, |(lr[i]?).getD 0| ≤ ((2 ^ 141 : ℕ) : ℤ)) ∧
      2 * ((sumColsAux allCols).getD j 0) = dotListH lr xVec.toList := by
    have hb : j / 58 < 10 := by omega
    have hthm : runYZBatch (58 * (j / 58)) 58 = true := by
      interval_cases (j / 58)
      · exact yzPackB0
      · exact yzPackB1
      · exact yzPackB2
      · exact yzPackB3
      · exact yzPackB4
      · exact yzPackB5
      · exact yzPackB6
      · exact yzPackB7
      · exact yzPackB8
      · exact yzPackB9
    rw [runYZBatch_eq] at hthm
    have hsp := checkYZSlice_spec (2 ^ 141) xVec.toList
      (symY5Blocks.toList.drop (58 * (j / 58))) ((sumColsAux allCols).drop (58 * (j / 58))) 58 (j % 58) hthm (by omega)
    simpa [List.getElem?_drop, getD_drop_zero, Nat.div_add_mod] using hsp
  apply packT_eq4
  · intro i j; exact icell4_sym_ints5 1 yBlocks5 i j
  · intro i j
    rw [symInt4_ints5, abs_mul, show |(2 : ℤ)| = 2 by norm_num]
    exact two_mul_le
      (icell4_abs_foldl 1 (by omega) yBlocks5 izero4 0 i j (by simp [icell4_izero]))
      (of_decide_eq_true boundSum_ok)
  · intro i j
    rw [read_eq_row_colH]
    simpa using (hall i.val i.isLt).2.1 j.val j.isLt
  · intro j
    have hcols : ∀ c ∈ allCols, c.size = 580 := fun c hc => by
      simpa using List.all_eq_true.mp colSizesOk_thm c hc
    have hpackJ : packBank4 xField (ints5 1 yBlocks5) j = (allCols.map (fun c => item c j.val)).sum := by
      have hbs : blockCols.map Prod.fst = yBlocks5 := rfl
      have hok : AllPackOk 1 j blockCols := ⟨fun w => FrontierCheckLF5_0.blk_FHLF2_1_Y w j, ⟨fun w => FrontierCheckLF5_1.blk_FHLF2_2_Y w j, ⟨fun w => FrontierCheckLF5_2.blk_FHLF2_3_Y w j, ⟨fun w => FrontierCheckLF5_3.blk_FHLF2_4_Y w j, ⟨fun w => FrontierCheckLF5_4.blk_FHLF2_5_Y w j, ⟨fun w => FrontierCheckLF5_5.blk_FHLF2_6_Y w j, ⟨fun w => FrontierCheckLF5_6.blk_FHLF2_7_Y w j, ⟨fun w => FrontierCheckLF5_7.blk_FHLF2_8_Y w j, ⟨fun w => FrontierCheckLF5_8.blk_FHLF2_9_Y w j, ⟨fun w => FrontierCheckLF5_9.blk_LF3_Y w j, ⟨fun w => FrontierCheckPPT5_Y1.blk_PPTFHLF_1_Y w j, ⟨fun w => FrontierCheckPPT5_Y2.blk_PPTFHLF_2_Y w j, ⟨fun w => FrontierCheckPPT5_Y3.blk_PPTFHLF_3_Y w j, ⟨fun w => FrontierCheckPPT5_Y4.blk_PPTFHLF_4_Y w j, ⟨fun w => FrontierCheckPPT5_Y5.blk_PPTFHLF_5_Y w j, ⟨fun w => FrontierCheckVB5_1.blk_VB4_1_Y 1 w j, ⟨fun w => FrontierCheckVB5_2.blk_VB4_2_Y 1 w j, ⟨fun w => FrontierCheckVB5_3.blk_VB4_3_Y 1 w j, ⟨fun w => FrontierCheckVB5_4.blk_VB4_4_Y 1 w j, ⟨fun w => FrontierCheckVB5_5.blk_VB4_5_Y 1 w j, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
      unfold ints5 allCols
      rw [← hbs, pack_foldl 1 j blockCols izero4 hok, packBank4_izero, zero_add]
    rw [hpackJ, ← sumColsAux_getD allCols hcols j.val j.isLt]
    obtain ⟨hlr, _, h2s⟩ := hall j.val j.isLt
    rw [h2s, dotListH_eq_sum _ _ 580 hlr (Nat.beq_eq.mp xVecLen), Finset.sum_range]
    apply Finset.sum_congr rfl; intro i _
    rw [read_eq_row_colH]
    have hxv : (xVec.toList[i.val]?).getD 0 = mon xField (FrontierWords.indexedWord4 i) := by
      simpa [item, Array.getElem?_toList] using xVec_eq i
    rw [hxv]

theorem symY5Blocks_eq (i j : N4) :
    (((read symY5Blocks : Matrix N4 N4 ℤ) i j : ℤ) : ℚ) =
      (denomStd5 : ℚ) * symmBank4 (assemble5 uDen5 1 yBlocks5) i j := by
  rw [symY5Blocks_symInt, ← denomStd5_eq]
  exact symInt5_eq (by norm_num [uDen5]) 1 (by omega) yBlocks5 i j

#print axioms symY5Blocks_eq
end FrontierPriceCheckY5
