/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Fast integer/rational checkers for the Option 5 multi-grade short-detector blocks (`c = 1..4`):
   1. Exact BEN matrix checkers (`benS`, `benW` at scale `D^2 = 10^16`) via `Strict` column-dot
      evaluation on the 580 word columns and conjugated `benWords c` columns.
   2. Exact `PPT-DET` cut-matrix checker (`cutS (detColumns c) D um` at scale `denom4 D`) via
      `Strict` depth-19 flat cell `BTree` (zero wide-integer radix packing overhead).
   3. Exact integer-cleared `rewardConst` evaluator (`∑_r rewardConst G C V u_r = c_num / c_den`)
      for both `BEN_c` (`6 × (580 + F)`) and `PPT-DET_c` (`6 × cols`). -/
import Frontier580ProductHelper
import FrontierPricePPT4
import ShortDetectors
import Frontier318RowSurplus

namespace FrontierPriceShort5
open Frontier580 Frontier580Structural FrontierPriceVB4 FrontierPriceLF4 FrontierPricePPT4
open Frontier580ProductHelper FrontierWords BigOperators
open scoped Matrix
open Frontier318 (RawWord Pair Term cutTerms)
open Frontier318Finite (rationalTable toReal)
open Frontier318Linear (row item scalar)
open FortyBoxArray

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unnecessarySimpa false

/-! ### 1. Grade column definitions (`benWords c`, `detCols c`) -/

def benWords (c : ℕ) : List N4 :=
  (List.finRange 580).filter (fun i => decide (i.val ≠ 0 ∧ FrontierWords.cost (indexedWord4 i) ≤ c))

def benWordsFast (c : ℕ) : List N4 :=
  match strictOfList forceListNat [] 11 Frontier580WordCache.cache.toList with
  | .val ct =>
    (List.finRange 580).filter (fun i =>
      decide (i.val ≠ 0 ∧ FrontierWords.cost (BTree.get ct i.val) ≤ c))
  | .dummy => []

theorem benWords_eq (c : ℕ) : benWords c = benWordsFast c := by
  unfold benWords benWordsFast
  rw [strictOfList_eq forceListNat forceListNat_eq]
  dsimp only
  apply List.filter_congr
  intro i _
  have hw : (Frontier580WordCache.cache.toList[i.val]?).getD [] = indexedWord4 i := by
    simpa [Array.getElem?_toList] using Frontier580WordCache.entry i
  rw [BTree.get_ofList [] 11 _ i.val (by have := i.isLt; omega), hw]

def detCols (c : ℕ) : List Pair :=
  let ws := (Frontier580WordCache.cache.toList.take 318).filter (fun (w : RawWord) =>
    decide (w.length ≤ 1 ∧ FrontierWords.cost w ≤ 10 - c))
  let vs := (Frontier580WordCache.cache.toList.take 318).filter (fun (v : RawWord) =>
    decide (v.length ≤ 1 ∧ FrontierWords.cost v ≤ c))
  ws.flatMap (fun w => vs.map (fun v => (w, v)))

theorem detColumns_eq (c : ℕ) : detColumns c = detCols c := by
  unfold detColumns detCols
  rw [Frontier580WordCache.linked, words4_take]

def benRowR (D : ℕ) (u : FortyBoxArray.Rows) (F : ℕ) (r : Fin u.size) : N4 ⊕ Fin F → ℝ
  | .inl i => (rowCoeff D u r i.val : ℝ)
  | .inr f => (rowCoeff D u r (580 + f.val) : ℝ)

/-! ### 2. Fast `BEN` matrix checker (`benS_eq_of_check`, `benW_eq_of_check`) -/

def buildBenBRow (phiVals : List ℕ) (inrVals : List ℤ) : BTree ℤ :=
  (List.zip phiVals inrVals).foldl (fun t pv =>
    match strictAddInt 11 t pv.1 pv.2 with
    | .val t' => t'
    | .dummy => t) (BTree.zero 11)

private theorem buildBenBRow_spec :
    ∀ (phis : List ℕ) (vs : List ℤ) (t0 : BTree ℤ),
      BTree.WF 11 t0 →
      (∀ p ∈ phis, p < 580) →
      vs.length = phis.length →
      let tFin := (List.zip phis vs).foldl (fun t pv =>
        match strictAddInt 11 t pv.1 pv.2 with
        | .val t' => t'
        | .dummy => t) t0
      BTree.WF 11 tFin ∧
      ∀ j : N4, BTree.get tFin j.val = BTree.get t0 j.val +
        ((List.range phis.length).map (fun k =>
          if (phis[k]?).getD 580 = j.val then (vs[k]?).getD 0 else 0)).sum
  | [], [], t0, hwf, _, _ => ⟨hwf, fun _ => by simp⟩
  | p :: ps, v :: vs, t0, hwf, hp580, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    dsimp only
    simp only [List.zip_cons_cons, List.foldl_cons]
    rw [strictAddInt_eq]
    dsimp only
    have hp : p < 580 := hp580 p (by simp)
    have hwf1 : BTree.WF 11 (BTree.addInt 11 t0 p v) := BTree.wf_addInt 11 t0 p v hwf
    obtain ⟨hwfFin, hgetFin⟩ := buildBenBRow_spec ps vs (BTree.addInt 11 t0 p v) hwf1
      (fun q hq => hp580 q (List.mem_cons_of_mem _ hq)) hlen
    refine ⟨hwfFin, fun j => ?_⟩
    rw [hgetFin j, BTree.get_addInt 11 t0 p v j.val hwf (by omega) (by have := j.isLt; omega)]
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
    ring
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, hlen => by simp at hlen

def forceMatInt : List (List ℤ) → Strict (List (List ℤ))
  | [] => .val []
  | r :: rs =>
    match forceListInt r, forceMatInt rs with
    | .val r', .val rs' => .val (r' :: rs')
    | _, _ => .dummy

theorem forceMatInt_eq : ∀ m : List (List ℤ), forceMatInt m = .val m
  | [] => rfl
  | _ :: rs => by simp [forceMatInt, forceListInt_eq, forceMatInt_eq rs]

def forceBTreeInt : BTree ℤ → Strict (BTree ℤ)
  | .leaf v => match forceInt v with | .val v' => .val (.leaf v') | .dummy => .dummy
  | .node l r =>
    match forceBTreeInt l, forceBTreeInt r with
    | .val l', .val r' => .val (.node l' r')
    | _, _ => .dummy

theorem forceBTreeInt_eq : ∀ t : BTree ℤ, forceBTreeInt t = .val t
  | .leaf _ => by simp [forceBTreeInt, forceInt_eq]
  | .node l r => by simp [forceBTreeInt, forceBTreeInt_eq l, forceBTreeInt_eq r]

def mulZ0 : ℤ → ℤ → ℤ
  | .ofNat 0, _ => .ofNat 0
  | _, .ofNat 0 => .ofNat 0
  | x, y => Int.mul x y

theorem mulZ0_eq : ∀ x y : ℤ, mulZ0 x y = mulZeroH x y
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), .ofNat 0 => by change (0 : ℤ) = _ * (0 : ℤ); simp
  | .ofNat (_ + 1), .ofNat (_ + 1) => rfl
  | .ofNat (_ + 1), .negSucc _ => rfl
  | .negSucc _, .ofNat 0 => by change (0 : ℤ) = _ * (0 : ℤ); simp
  | .negSucc _, .ofNat (_ + 1) => rfl
  | .negSucc _, .negSucc _ => rfl

def dotZ : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => Int.add (mulZ0 x y) (dotZ xs ys)
  | _, _ => .ofNat 0

theorem dotZ_eq : ∀ xs ys : List ℤ, dotZ xs ys = dotListH xs ys
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    change Int.add (mulZ0 x y) (dotZ xs ys) = mulZeroH x y + dotListH xs ys
    rw [mulZ0_eq, dotZ_eq xs ys]
    rfl

theorem dotZ_eq_dotList : ∀ xs ys : List ℤ, dotZ xs ys = dotList xs ys
  | [], _ => rfl
  | _ :: _, [] => by simp [dotZ, dotList]
  | x :: xs, y :: ys => by
    rw [dotZ_eq, dotListH, mulZeroH_eq, dotList, mulZero_eq, ← dotZ_eq, dotZ_eq_dotList xs ys]

def checkBenSWInner (ai bi : List ℤ) :
    List (List ℤ) → List (List ℤ) → List ℤ → List ℤ → Bool
  | [], [], [], [] => true
  | aj :: ajs, bj :: bjs, s :: ss, w :: ws =>
    eqIntH s (Int.add (dotZ ai aj) (dotZ bi bj)) &&
    eqIntH w (Int.add (dotZ ai bj) (dotZ bi aj)) &&
    checkBenSWInner ai bi ajs bjs ss ws
  | _, _, _, _ => false

private theorem checkBenSWInner_spec (ai bi : List ℤ) :
    ∀ (ajs bjs : List (List ℤ)) (rs rw : List ℤ),
      ajs.length = bjs.length →
      checkBenSWInner ai bi ajs bjs rs rw = true →
      rs = List.zipWith (fun aj bj => dotListH ai aj + dotListH bi bj) ajs bjs ∧
      rw = List.zipWith (fun aj bj => dotListH ai bj + dotListH bi aj) ajs bjs
  | [], [], [], [], _, _ => ⟨rfl, rfl⟩
  | [], [], [], _ :: _, _, h => by simp [checkBenSWInner] at h
  | [], [], _ :: _, _, _, h => by simp [checkBenSWInner] at h
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, h => by simp [checkBenSWInner] at h
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp [checkBenSWInner] at h
  | aj :: ajs, bj :: bjs, s :: ss, w :: ws, hlen, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [checkBenSWInner, Bool.and_eq_true] at h
    rcases h with ⟨⟨hs, hw⟩, hrest⟩
    obtain ⟨ihs, ihw⟩ := checkBenSWInner_spec ai bi ajs bjs ss ws hlen hrest
    have hs' : s = dotListH ai aj + dotListH bi bj := by
      have e := eqIntH_eq hs; simp only [dotZ_eq] at e; exact e
    have hw' : w = dotListH ai bj + dotListH bi aj := by
      have e := eqIntH_eq hw; simp only [dotZ_eq] at e; exact e
    exact ⟨by simp [hs', ihs], by simp [hw', ihw]⟩

def checkBenSWOuter (allA allB : List (List ℤ)) :
    List (List ℤ) → List (List ℤ) → List (List ℤ) → List (List ℤ) → Bool
  | [], [], [], [] => true
  | ai :: ais, bi :: bis, rs :: rss, rw :: rws =>
    checkBenSWInner ai bi allA allB rs rw &&
    checkBenSWOuter allA allB ais bis rss rws
  | _, _, _, _ => false

private theorem checkBenSWOuter_spec (allA allB : List (List ℤ)) (hAB : allA.length = allB.length) :
    ∀ (ais bis sRows wRows : List (List ℤ)),
      ais.length = bis.length →
      checkBenSWOuter allA allB ais bis sRows wRows = true →
      sRows = List.zipWith (fun ai bi =>
        List.zipWith (fun aj bj => dotListH ai aj + dotListH bi bj) allA allB) ais bis ∧
      wRows = List.zipWith (fun ai bi =>
        List.zipWith (fun aj bj => dotListH ai bj + dotListH bi aj) allA allB) ais bis
  | [], [], [], [], _, _ => ⟨rfl, rfl⟩
  | [], [], [], _ :: _, _, h => by simp [checkBenSWOuter] at h
  | [], [], _ :: _, _, _, h => by simp [checkBenSWOuter] at h
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, [], _, _, h => by simp [checkBenSWOuter] at h
  | _ :: _, _ :: _, _ :: _, [], _, h => by simp [checkBenSWOuter] at h
  | ai :: ais, bi :: bis, rs :: rss, rw :: rws, hlen, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [checkBenSWOuter, Bool.and_eq_true] at h
    obtain ⟨hs, hw⟩ := checkBenSWInner_spec ai bi allA allB rs rw hAB h.1
    obtain ⟨ihs, ihw⟩ := checkBenSWOuter_spec allA allB hAB ais bis rss rws hlen h.2
    exact ⟨by simp [hs, ihs], by simp [hw, ihw]⟩

def btreeGetLF {α : Type} : BTree α → ℕ → α
  | .leaf v, _ => v
  | .node l r, k =>
    if Nat.beq (Nat.mod k 2) 0 then btreeGetLF l (Nat.div k 2)
    else btreeGetLF r (Nat.div k 2)

private theorem btreeGetLF_eq {α : Type} : ∀ (t : BTree α) (k : ℕ), btreeGetLF t k = BTree.get t k
  | .leaf _, _ => rfl
  | .node l r, k => by
    unfold btreeGetLF BTree.get
    change (if Nat.beq (k % 2) 0 then btreeGetLF l (k / 2) else btreeGetLF r (k / 2)) = _
    by_cases h : k % 2 = 0
    · simp [Nat.beq_eq.mpr h, h, btreeGetLF_eq l (k / 2)]
    · simp [Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h), h, btreeGetLF_eq r (k / 2)]

def checkBenSWSlice (c start len : ℕ) (tabU tabS tabW : FortyBoxArray.Rows) : Bool :=
  let phiVals := (benWordsFast c).map Fin.val
  let fLen := phiVals.length
  let sSlice := ((tabS.toList.drop start).take len).map Array.toList
  let wSlice := ((tabW.toList.drop start).take len).map Array.toList
  match forceMatInt (tabU.toList.map Array.toList) with
  | .val uRows =>
    if !(Nat.beq sSlice.length len && Nat.beq wSlice.length len &&
         uRows.all (fun r => Nat.beq r.length (Nat.add 580 fLen))) then false
    else
      let aRows := uRows.map (fun r => r.take 580)
      let bRows := uRows.map (fun r =>
        match forceBTreeInt (buildBenBRow phiVals (r.drop 580)) with
        | .val bt => (List.range 580).map (fun j => btreeGetLF bt j)
        | .dummy => [])
      match forceMatInt (transposeL 580 aRows),
            forceMatInt (transposeL 580 bRows) with
      | .val aCols, .val bCols =>
        checkBenSWOuter aCols bCols
          ((aCols.drop start).take len) ((bCols.drop start).take len)
          sSlice wSlice
      | _, _ => false
  | _ => false

theorem benSW_row_of_slice (c start len : ℕ) {D : ℕ} (hD : 0 < D)
    {tabU tabS tabW : FortyBoxArray.Rows}
    (hchk : checkBenSWSlice c start len tabU tabS tabW = true)
    (i j : N4) (hlo : start ≤ i.val) (hhi : i.val < start + len) :
    benS (benWords c).get (benRowR D tabU (benWords c).length) i j =
      toReal (rationalTable (FortyBoxArray.read tabS : Matrix N4 N4 ℤ) ((D : ℤ) * (D : ℤ))) i j ∧
    benW (benWords c).get (benRowR D tabU (benWords c).length) i j =
      toReal (rationalTable (FortyBoxArray.read tabW : Matrix N4 N4 ℤ) ((D : ℤ) * (D : ℤ))) i j := by
  unfold checkBenSWSlice at hchk
  rw [← benWords_eq c, forceMatInt_eq] at hchk
  set phiVals := (benWords c).map Fin.val
  set fLen := phiVals.length
  set uRows := tabU.toList.map Array.toList
  set sSlice := ((tabS.toList.drop start).take len).map Array.toList
  set wSlice := ((tabW.toList.drop start).take len).map Array.toList
  dsimp only at hchk
  by_cases hrect : (Nat.beq sSlice.length len && Nat.beq wSlice.length len &&
       uRows.all (fun r => Nat.beq r.length (Nat.add 580 fLen))) = true
  · rw [hrect] at hchk
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hchk
    have hbRows_eq : (uRows.map fun r =>
        match forceBTreeInt (buildBenBRow phiVals (r.drop 580)) with
        | .val bt => (List.range 580).map (fun j => btreeGetLF bt j)
        | .dummy => []) =
        (uRows.map fun r =>
          let bt := buildBenBRow phiVals (r.drop 580)
          (List.range 580).map (fun j => BTree.get bt j)) := by
      apply List.map_congr_left
      intro r _; simp [forceBTreeInt_eq, btreeGetLF_eq]
    rw [hbRows_eq, forceMatInt_eq, forceMatInt_eq] at hchk
    try dsimp only at hchk
    simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hrect
    rcases hrect with ⟨⟨hsLen, hwLen⟩, huMem⟩
    have huMem' : ∀ r ∈ uRows, r.length = 580 + fLen := huMem
    set aRows := uRows.map (fun r => r.take 580)
    set bRows := uRows.map (fun r =>
      let bt := buildBenBRow phiVals (r.drop 580)
      (List.range 580).map (fun j => BTree.get bt j))
    set aCols := transposeL 580 aRows
    set bCols := transposeL 580 bRows
    have haMem : ∀ r ∈ aRows, r.length = 580 := by
      intro r hr; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
      have := huMem' u hu; simp; omega
    have hbMem : ∀ r ∈ bRows, r.length = 580 := by
      intro r hr; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr; simp
    have haColsLen : aCols.length = 580 := transposeL_length 580 aRows haMem
    have hbColsLen : bCols.length = 580 := transposeL_length 580 bRows hbMem
    set rank := uRows.length
    have hRankEq : rank = tabU.size := by simp [rank, uRows]
    have haLenR : aRows.length = rank := by simp [aRows, rank]
    have hbLenR : bRows.length = rank := by simp [bRows, rank]
    have haColLen (x : N4) : ((aCols[x.val]?).getD []).length = rank := by
      have hxT : x.val < aCols.length := by rw [haColsLen]; exact x.isLt
      rw [List.getElem?_eq_getElem hxT, Option.getD_some, ← haLenR]
      exact transposeL_mem_length 580 aRows haMem _ (List.getElem_mem hxT)
    have hbColLen (x : N4) : ((bCols[x.val]?).getD []).length = rank := by
      have hxT : x.val < bCols.length := by rw [hbColsLen]; exact x.isLt
      rw [List.getElem?_eq_getElem hxT, Option.getD_some, ← hbLenR]
      exact transposeL_mem_length 580 bRows hbMem _ (List.getElem_mem hxT)
    have haColGet (x : N4) (r : Fin tabU.size) :
        ((((aCols[x.val]?).getD [])[r.val]?).getD 0 : ℝ) / (D : ℝ) =
          benA (benRowR D tabU (benWords c).length r) x := by
      have htd := transposeL_getD 580 aRows haMem r.val x.val
      simp only [List.getD_eq_getElem?_getD] at htd
      rw [htd]
      have hrU : r.val < tabU.toList.length := by simpa using r.isLt
      simp only [aRows, uRows, List.map_map, Function.comp_def, List.getElem?_map, List.getElem?_eq_getElem hrU,
        Option.map_some, Option.getD_some, List.getElem?_take_of_lt x.isLt, Array.getElem?_toList, Array.getElem_toList,
        benA, benRowR, rowCoeff, coord, Array.getElem?_eq_getElem r.isLt, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    have hbColGet (x : N4) (r : Fin tabU.size) :
        ((((bCols[x.val]?).getD [])[r.val]?).getD 0 : ℝ) / (D : ℝ) =
          benB (benWords c).get (benRowR D tabU (benWords c).length r) x := by
      have htd := transposeL_getD 580 bRows hbMem r.val x.val
      simp only [List.getD_eq_getElem?_getD] at htd
      rw [htd]
      have hrU : r.val < tabU.toList.length := by simpa using r.isLt
      simp only [bRows, uRows, List.map_map, Function.comp_def, List.getElem?_map, List.getElem?_eq_getElem hrU,
        Option.map_some, Option.getD_some, List.getElem?_range x.isLt]
      set rowL := tabU.toList[r.val].toList
      have hrowLen : rowL.length = 580 + fLen :=
        huMem' rowL (List.mem_map.mpr ⟨tabU.toList[r.val], List.getElem_mem hrU, rfl⟩)
      have hdropLen : (rowL.drop 580).length = phiVals.length := by simp [hrowLen, fLen]
      have hphi580 : ∀ p ∈ phiVals, p < 580 := by
        intro p hp; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp; exact y.isLt
      obtain ⟨_, hbSpec⟩ := buildBenBRow_spec phiVals (rowL.drop 580) (BTree.zero 11) (BTree.wf_zero 11) hphi580 hdropLen
      unfold buildBenBRow
      rw [hbSpec x, BTree.get_zero, zero_add]
      have hphiLen : phiVals.length = (benWords c).length := by simp [phiVals]
      rw [hphiLen, list_range_sum (benWords c).length, Int.cast_sum, Finset.sum_div]
      unfold benB
      apply Finset.sum_congr rfl; intro f _
      have hfPhi : (phiVals[f.val]?).getD 580 = ((benWords c).get f).val := by
        simp [phiVals, List.getElem?_map, List.getElem?_eq_getElem f.isLt, List.get_eq_getElem]
      rw [hfPhi]
      have heqF : (((benWords c).get f).val = x.val) ↔ ((benWords c).get f = x) := by rw [Fin.ext_iff]
      simp only [heqF]
      split_ifs
      · simp only [rowL, List.getElem?_drop, Array.getElem?_toList, Array.getElem_toList,
          benRowR, rowCoeff, coord, Array.getElem?_eq_getElem r.isLt, Option.getD_some,
          Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
      · simp
    have hAB : aCols.length = bCols.length := by rw [haColsLen, hbColsLen]
    have hABSlice : ((aCols.drop start).take len).length = ((bCols.drop start).take len).length := by
      simp [haColsLen, hbColsLen]
    obtain ⟨hSEq, hWEq⟩ := checkBenSWOuter_spec aCols bCols hAB
      ((aCols.drop start).take len) ((bCols.drop start).take len) sSlice wSlice hABSlice hchk
    set d := i.val - start
    have hdLt : d < len := by omega
    have hiEq : start + d = i.val := by omega
    have hiA : i.val < aCols.length := by rw [haColsLen]; exact i.isLt
    have hjA : j.val < aCols.length := by rw [haColsLen]; exact j.isLt
    have hiB : i.val < bCols.length := by rw [hbColsLen]; exact i.isLt
    have hjB : j.val < bCols.length := by rw [hbColsLen]; exact j.isLt
    have hdA : d < ((aCols.drop start).take len).length := by
      simp only [List.length_take, List.length_drop, haColsLen]; have := i.isLt; omega
    have hdB : d < ((bCols.drop start).take len).length := by
      simp only [List.length_take, List.length_drop, hbColsLen]; have := i.isLt; omega
    have hiTabS : i.val < tabS.toList.length := by
      have : len = min len (tabS.toList.length - start) := by simpa [sSlice] using hsLen.symm
      omega
    have hiTabW : i.val < tabW.toList.length := by
      have : len = min len (tabW.toList.length - start) := by simpa [wSlice] using hwLen.symm
      omega
    have hsSliceD : (sSlice[d]?).getD [] = tabS.toList[i.val].toList := by
      simp only [sSlice, List.getElem?_map, List.getElem?_take_of_lt hdLt, List.getElem?_drop, hiEq,
        List.getElem?_eq_getElem hiTabS, Option.map_some, Option.getD_some]
    have hwSliceD : (wSlice[d]?).getD [] = tabW.toList[i.val].toList := by
      simp only [wSlice, List.getElem?_map, List.getElem?_take_of_lt hdLt, List.getElem?_drop, hiEq,
        List.getElem?_eq_getElem hiTabW, Option.map_some, Option.getD_some]
    have haSliceD : ((aCols.drop start).take len)[d] = aCols[i.val] := by
      simp [List.getElem_take, List.getElem_drop, hiEq]
    have hbSliceD : ((bCols.drop start).take len)[d] = bCols[i.val] := by
      simp [List.getElem_take, List.getElem_drop, hiEq]
    have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    let eR : Fin rank ≃ Fin tabU.size := finCongr hRankEq
    constructor
    · have hSij : ((tabS.toList[i.val].toList)[j.val]?).getD 0 =
          dotListH ((aCols[i.val]?).getD []) ((aCols[j.val]?).getD []) +
          dotListH ((bCols[i.val]?).getD []) ((bCols[j.val]?).getD []) := by
        rw [← hsSliceD, hSEq]
        simp [List.getElem?_zipWith, List.getElem?_eq_getElem hdA, List.getElem?_eq_getElem hdB,
          haSliceD, hbSliceD, List.getElem?_eq_getElem hiA, List.getElem?_eq_getElem hiB,
          List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hjB]
      have hSRead : (FortyBoxArray.read tabS : Matrix N4 N4 ℤ) i j = ((tabS.toList[i.val].toList)[j.val]?).getD 0 := by
        simp [FortyBoxArray.read, get_eq_getDH, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiTabS]
      rw [dotListH_eq_sum _ _ rank (haColLen i) (haColLen j),
          dotListH_eq_sum _ _ rank (hbColLen i) (hbColLen j),
          ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hSij
      unfold benS
      rw [← Equiv.sum_comp eR]
      simp only [toReal, rationalTable, hSRead, hSij, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
        Rat.cast_add, Rat.cast_sum, Rat.cast_mul,
        Int.cast_add, Int.cast_sum, Int.cast_mul, add_div, Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _
      have ha1 := haColGet i (eR r)
      have ha2 := haColGet j (eR r)
      have hb1 := hbColGet i (eR r)
      have hb2 := hbColGet j (eR r)
      have hrv : (eR r).val = r.val := rfl
      rw [hrv] at ha1 ha2 hb1 hb2
      rw [← ha1, ← ha2, ← hb1, ← hb2]
      push_cast; field_simp
    · have hWij : ((tabW.toList[i.val].toList)[j.val]?).getD 0 =
          dotListH ((aCols[i.val]?).getD []) ((bCols[j.val]?).getD []) +
          dotListH ((bCols[i.val]?).getD []) ((aCols[j.val]?).getD []) := by
        rw [← hwSliceD, hWEq]
        simp [List.getElem?_zipWith, List.getElem?_eq_getElem hdA, List.getElem?_eq_getElem hdB,
          haSliceD, hbSliceD, List.getElem?_eq_getElem hiA, List.getElem?_eq_getElem hiB,
          List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hjB]
      have hWRead : (FortyBoxArray.read tabW : Matrix N4 N4 ℤ) i j = ((tabW.toList[i.val].toList)[j.val]?).getD 0 := by
        simp [FortyBoxArray.read, get_eq_getDH, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiTabW]
      rw [dotListH_eq_sum _ _ rank (haColLen i) (hbColLen j),
          dotListH_eq_sum _ _ rank (hbColLen i) (haColLen j),
          ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hWij
      unfold benW
      rw [← Equiv.sum_comp eR]
      simp only [toReal, rationalTable, hWRead, hWij, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
        Rat.cast_add, Rat.cast_sum, Rat.cast_mul,
        Int.cast_add, Int.cast_sum, Int.cast_mul, add_div, Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _
      have ha1 := haColGet i (eR r)
      have ha2 := haColGet j (eR r)
      have hb1 := hbColGet i (eR r)
      have hb2 := hbColGet j (eR r)
      have hrv : (eR r).val = r.val := rfl
      rw [hrv] at ha1 ha2 hb1 hb2
      rw [← ha1, ← ha2, ← hb1, ← hb2]
      push_cast; field_simp
  · rw [Bool.eq_false_iff.mpr hrect] at hchk
    cases hchk

theorem benSW_eq_of_slices (c : ℕ) {D : ℕ} (hD : 0 < D)
    {tabU tabS tabW : FortyBoxArray.Rows}
    (b0 : checkBenSWSlice c 0 58 tabU tabS tabW = true)
    (b1 : checkBenSWSlice c 58 58 tabU tabS tabW = true)
    (b2 : checkBenSWSlice c 116 58 tabU tabS tabW = true)
    (b3 : checkBenSWSlice c 174 58 tabU tabS tabW = true)
    (b4 : checkBenSWSlice c 232 58 tabU tabS tabW = true)
    (b5 : checkBenSWSlice c 290 58 tabU tabS tabW = true)
    (b6 : checkBenSWSlice c 348 58 tabU tabS tabW = true)
    (b7 : checkBenSWSlice c 406 58 tabU tabS tabW = true)
    (b8 : checkBenSWSlice c 464 58 tabU tabS tabW = true)
    (b9 : checkBenSWSlice c 522 58 tabU tabS tabW = true) :
    benS (benWords c).get (benRowR D tabU (benWords c).length) =
      toReal (rationalTable (FortyBoxArray.read tabS : Matrix N4 N4 ℤ) ((D : ℤ) * (D : ℤ))) ∧
    benW (benWords c).get (benRowR D tabU (benWords c).length) =
      toReal (rationalTable (FortyBoxArray.read tabW : Matrix N4 N4 ℤ) ((D : ℤ) * (D : ℤ))) := by
  have hcell (i j : N4) :
      benS (benWords c).get (benRowR D tabU (benWords c).length) i j =
        toReal (rationalTable (FortyBoxArray.read tabS : Matrix N4 N4 ℤ) ((D : ℤ) * (D : ℤ))) i j ∧
      benW (benWords c).get (benRowR D tabU (benWords c).length) i j =
        toReal (rationalTable (FortyBoxArray.read tabW : Matrix N4 N4 ℤ) ((D : ℤ) * (D : ℤ))) i j := by
    by_cases h1 : i.val < 58
    · exact benSW_row_of_slice c 0 58 hD b0 i j (by omega) h1
    · by_cases h2 : i.val < 116
      · exact benSW_row_of_slice c 58 58 hD b1 i j (by omega) h2
      · by_cases h3 : i.val < 174
        · exact benSW_row_of_slice c 116 58 hD b2 i j (by omega) h3
        · by_cases h4 : i.val < 232
          · exact benSW_row_of_slice c 174 58 hD b3 i j (by omega) h4
          · by_cases h5 : i.val < 290
            · exact benSW_row_of_slice c 232 58 hD b4 i j (by omega) h5
            · by_cases h6 : i.val < 348
              · exact benSW_row_of_slice c 290 58 hD b5 i j (by omega) h6
              · by_cases h7 : i.val < 406
                · exact benSW_row_of_slice c 348 58 hD b6 i j (by omega) h7
                · by_cases h8 : i.val < 464
                  · exact benSW_row_of_slice c 406 58 hD b7 i j (by omega) h8
                  · by_cases h9 : i.val < 522
                    · exact benSW_row_of_slice c 464 58 hD b8 i j (by omega) h9
                    · exact benSW_row_of_slice c 522 58 hD b9 i j (by omega) (by have := i.isLt; omega)
  exact ⟨funext fun i => funext fun j => (hcell i j).1, funext fun i => funext fun j => (hcell i j).2⟩

/-! ### 3. Fast `PPT-DET` `cutS` checker (`detCutS_eq_of_check`) via depth-19 cell `BTree` -/

theorem cutS_symInt_eq (cols : List Pair) {D : ℕ} (hD : 0 < D) (u : FortyBoxArray.Rows) (i j : N4) :
    cutS cols D u i j =
      ((symInt4 (iexpand4 cols u cutTerms izero4) i j : ℤ) : ℝ) / (denom4 D : ℝ) := by
  have hag : agrees4 D (expandG4 cols (gramAt D u) cutTerms emptyBank4)
      (iexpand4 cols u cutTerms izero4) :=
    expand_agrees4 hD cols u cutTerms (fun a _ b _ => integral_cut4 a b) (izero_agrees4 D)
  have h1 := hag i j
  have h2 := hag j i
  have hd0 : (denom4 D : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (denom4 D : ℚ) := by
      unfold denom4 weightScale
      have hdpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
      positivity
    exact this.ne'
  have hrat : symmBank4 (expandG4 cols (gramAt D u) cutTerms emptyBank4) i j =
      (symInt4 (iexpand4 cols u cutTerms izero4) i j : ℚ) / (denom4 D : ℚ) := by
    unfold symmBank4 symInt4
    push_cast
    apply eq_div_of_mul_eq hd0
    linear_combination (h1 + h2) / 2
  unfold cutS castM4
  rw [hrat]
  push_cast
  rfl

inductive MTree (α : Type) where
  | leaf (v : α)
  | node (l r : MTree α)

def MTree.zero1 : ℕ → MTree ℤ
  | 0 => .leaf (.ofNat 0)
  | d + 1 => let z := MTree.zero1 d; .node z z

def MTree.zero2 : ℕ → ℕ → MTree (MTree ℤ)
  | 0, dc => .leaf (MTree.zero1 dc)
  | dr + 1, dc => let z := MTree.zero2 dr dc; .node z z

def MTree.get {α : Type} (dflt : α) : ℕ → MTree α → ℕ → α
  | 0, .leaf v, _ => v
  | d + 1, .node l r, k =>
    let half := Nat.pow 2 d
    if Nat.ble (Nat.succ k) half then MTree.get dflt d l k else MTree.get dflt d r (Nat.sub k half)
  | _, _, _ => dflt

def MTree.WF : ℕ → MTree ℤ → Prop
  | 0, .leaf _ => True
  | 0, .node _ _ => False
  | _ + 1, .leaf _ => False
  | d + 1, .node l r => MTree.WF d l ∧ MTree.WF d r

def MTree.WF2 : ℕ → ℕ → MTree (MTree ℤ) → Prop
  | 0, dc, .leaf rowT => MTree.WF dc rowT
  | 0, _, .node _ _ => False
  | _ + 1, _, .leaf _ => False
  | dr + 1, dc, .node l r => MTree.WF2 dr dc l ∧ MTree.WF2 dr dc r

private theorem mtree_wf_zero1 : ∀ d : ℕ, MTree.WF d (MTree.zero1 d)
  | 0 => trivial
  | d + 1 => ⟨mtree_wf_zero1 d, mtree_wf_zero1 d⟩

private theorem mtree_get_zero1 : ∀ (d k : ℕ), MTree.get 0 d (MTree.zero1 d) k = 0
  | 0, _ => rfl
  | d + 1, k => by
    simp only [MTree.zero1, MTree.get]
    split_ifs <;> exact mtree_get_zero1 d _

private theorem mtree_wf_zero2 : ∀ (dr dc : ℕ), MTree.WF2 dr dc (MTree.zero2 dr dc)
  | 0, dc => mtree_wf_zero1 dc
  | dr + 1, dc => ⟨mtree_wf_zero2 dr dc, mtree_wf_zero2 dr dc⟩

private theorem mtree_get_zero2 : ∀ (dr dc i j : ℕ),
    MTree.get 0 dc (MTree.get (.leaf 0) dr (MTree.zero2 dr dc) i) j = 0
  | 0, dc, _, j => mtree_get_zero1 dc j
  | dr + 1, dc, i, j => by
    simp only [MTree.zero2, MTree.get]
    split_ifs <;> exact mtree_get_zero2 dr dc _ j

def MTree.add1 : ℕ → MTree ℤ → ℕ → ℤ → Strict (MTree ℤ)
  | 0, .leaf v, _, δ =>
    match forceInt (Int.add v δ) with
    | .val s => .val (.leaf s)
    | .dummy => .dummy
  | d + 1, .node l r, k, δ =>
    let half := Nat.pow 2 d
    if Nat.ble (Nat.succ k) half then
      match MTree.add1 d l k δ with
      | .val l' => .val (.node l' r)
      | .dummy => .dummy
    else
      match MTree.add1 d r (Nat.sub k half) δ with
      | .val r' => .val (.node l r')
      | .dummy => .dummy
  | _, t, _, _ => .val t

private theorem nat_pow2_eq (n : ℕ) : Nat.pow 2 n = 2 ^ n := rfl
private theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl

private theorem mtree_add1_spec :
    ∀ (d : ℕ) (t t' : MTree ℤ) (idx : ℕ) (δ : ℤ),
      MTree.WF d t → idx < 2 ^ d →
      MTree.add1 d t idx δ = .val t' →
      MTree.WF d t' ∧
      ∀ j < 2 ^ d, MTree.get 0 d t' j = MTree.get 0 d t j + (if idx = j then δ else 0)
  | 0, .leaf v, t', idx, δ, _, hidx, hs => by
    have hi0 : idx = 0 := by omega
    subst hi0
    unfold MTree.add1 at hs
    rw [forceInt_eq] at hs
    obtain rfl := Strict.val.inj hs
    refine ⟨trivial, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simp [MTree.get]
  | 0, .node _ _, _, _, _, hwf, _, _ => False.elim hwf
  | _ + 1, .leaf _, _, _, _, hwf, _, _ => False.elim hwf
  | d + 1, .node l r, t', idx, δ, ⟨hwl, hwr⟩, hidx, hs => by
    unfold MTree.add1 at hs
    simp only [nat_pow2_eq, nat_sub_eq] at hs
    have h2d1 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hi : Nat.ble (Nat.succ idx) (2 ^ d) = true
    · rw [if_pos hi] at hs
      have hiLt : idx < 2 ^ d := by have := Nat.ble_eq.mp hi; omega
      cases hl : MTree.add1 d l idx δ with
      | dummy => rw [hl] at hs; cases hs
      | val l' =>
        rw [hl] at hs
        obtain rfl := Strict.val.inj hs
        obtain ⟨hwl', hgl'⟩ := mtree_add1_spec d l l' idx δ hwl hiLt hl
        refine ⟨⟨hwl', hwr⟩, fun j hj => ?_⟩
        simp only [MTree.get, nat_pow2_eq, nat_sub_eq]
        by_cases hjB : Nat.ble (Nat.succ j) (2 ^ d) = true
        · rw [if_pos hjB, if_pos hjB]
          have hjLt : j < 2 ^ d := by have := Nat.ble_eq.mp hjB; omega
          exact hgl' j hjLt
        · rw [if_neg hjB, if_neg hjB]
          have hjGe : 2 ^ d ≤ j := by have := mt Nat.ble_eq.mpr hjB; omega
          have hne : idx ≠ j := by omega
          simp [hne]
    · rw [if_neg hi] at hs
      have hiGe : 2 ^ d ≤ idx := by have := mt Nat.ble_eq.mpr hi; omega
      have hiSub : idx - 2 ^ d < 2 ^ d := by omega
      cases hr : MTree.add1 d r (idx - 2 ^ d) δ with
      | dummy => rw [hr] at hs; cases hs
      | val r' =>
        rw [hr] at hs
        obtain rfl := Strict.val.inj hs
        obtain ⟨hwr', hgr'⟩ := mtree_add1_spec d r r' (idx - 2 ^ d) δ hwr hiSub hr
        refine ⟨⟨hwl, hwr'⟩, fun j hj => ?_⟩
        simp only [MTree.get, nat_pow2_eq, nat_sub_eq]
        by_cases hjB : Nat.ble (Nat.succ j) (2 ^ d) = true
        · rw [if_pos hjB, if_pos hjB]
          have hjLt : j < 2 ^ d := by have := Nat.ble_eq.mp hjB; omega
          have hne : idx ≠ j := by omega
          simp [hne]
        · rw [if_neg hjB, if_neg hjB]
          have hjGe : 2 ^ d ≤ j := by have := mt Nat.ble_eq.mpr hjB; omega
          have hjSub : j - 2 ^ d < 2 ^ d := by omega
          have hg := hgr' (j - 2 ^ d) hjSub
          have heq : (idx - 2 ^ d = j - 2 ^ d) ↔ (idx = j) := by omega
          simp only [heq] at hg
          exact hg

def MTree.add2 : ℕ → ℕ → MTree (MTree ℤ) → ℕ → ℕ → ℤ → Strict (MTree (MTree ℤ))
  | 0, dc, .leaf rowT, _, kj, δ =>
    match MTree.add1 dc rowT kj δ with
    | .val rowT' => .val (.leaf rowT')
    | .dummy => .dummy
  | dr + 1, dc, .node l r, ki, kj, δ =>
    let half := Nat.pow 2 dr
    if Nat.ble (Nat.succ ki) half then
      match MTree.add2 dr dc l ki kj δ with
      | .val l' => .val (.node l' r)
      | .dummy => .dummy
    else
      match MTree.add2 dr dc r (Nat.sub ki half) kj δ with
      | .val r' => .val (.node l r')
      | .dummy => .dummy
  | _, _, t, _, _, _ => .val t

private theorem mtree_add2_spec :
    ∀ (dr dc : ℕ) (t t' : MTree (MTree ℤ)) (ki kj : ℕ) (δ : ℤ),
      MTree.WF2 dr dc t → ki < 2 ^ dr → kj < 2 ^ dc →
      MTree.add2 dr dc t ki kj δ = .val t' →
      MTree.WF2 dr dc t' ∧
      ∀ i < 2 ^ dr, ∀ j < 2 ^ dc,
        MTree.get 0 dc (MTree.get (.leaf 0) dr t' i) j =
          MTree.get 0 dc (MTree.get (.leaf 0) dr t i) j + (if ki = i ∧ kj = j then δ else 0)
  | 0, dc, .leaf rowT, t', ki, kj, δ, hwf, hki, hkj, hs => by
    have hki0 : ki = 0 := by omega
    subst hki0
    unfold MTree.add2 at hs
    cases hr : MTree.add1 dc rowT kj δ with
    | dummy => rw [hr] at hs; cases hs
    | val rowT' =>
      rw [hr] at hs
      obtain rfl := Strict.val.inj hs
      obtain ⟨hwf', hg'⟩ := mtree_add1_spec dc rowT rowT' kj δ hwf hkj hr
      refine ⟨hwf', fun i hi j hj => ?_⟩
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [MTree.get] using hg' j hj
  | 0, _, .node _ _, _, _, _, _, hwf, _, _, _ => False.elim hwf
  | _ + 1, _, .leaf _, _, _, _, _, hwf, _, _, _ => False.elim hwf
  | dr + 1, dc, .node l r, t', ki, kj, δ, ⟨hwl, hwr⟩, hki, hkj, hs => by
    unfold MTree.add2 at hs
    simp only [nat_pow2_eq, nat_sub_eq] at hs
    have h2d1 : 2 ^ (dr + 1) = 2 ^ dr + 2 ^ dr := by rw [Nat.pow_succ]; omega
    by_cases hi : Nat.ble (Nat.succ ki) (2 ^ dr) = true
    · rw [if_pos hi] at hs
      have hiLt : ki < 2 ^ dr := by have := Nat.ble_eq.mp hi; omega
      cases hl : MTree.add2 dr dc l ki kj δ with
      | dummy => rw [hl] at hs; cases hs
      | val l' =>
        rw [hl] at hs
        obtain rfl := Strict.val.inj hs
        obtain ⟨hwl', hgl'⟩ := mtree_add2_spec dr dc l l' ki kj δ hwl hiLt hkj hl
        refine ⟨⟨hwl', hwr⟩, fun i hi2 j hj => ?_⟩
        by_cases hiB : Nat.ble (Nat.succ i) (2 ^ dr) = true
        · have hiLt2 : i < 2 ^ dr := by have := Nat.ble_eq.mp hiB; omega
          change MTree.get 0 dc (if Nat.ble (Nat.succ i) (2 ^ dr) = true then MTree.get (.leaf 0) dr l' i else _) j =
            MTree.get 0 dc (if Nat.ble (Nat.succ i) (2 ^ dr) = true then MTree.get (.leaf 0) dr l i else _) j + _
          rw [if_pos hiB, if_pos hiB]
          exact hgl' i hiLt2 j hj
        · have hiGe2 : 2 ^ dr ≤ i := by have := mt Nat.ble_eq.mpr hiB; omega
          have hne : ki ≠ i := by omega
          change MTree.get 0 dc (if Nat.ble (Nat.succ i) (2 ^ dr) = true then _ else MTree.get (.leaf 0) dr r (i - 2 ^ dr)) j =
            MTree.get 0 dc (if Nat.ble (Nat.succ i) (2 ^ dr) = true then _ else MTree.get (.leaf 0) dr r (i - 2 ^ dr)) j + _
          rw [if_neg hiB, if_neg hiB]
          simp [hne]
    · rw [if_neg hi] at hs
      have hiGe : 2 ^ dr ≤ ki := by have := mt Nat.ble_eq.mpr hi; omega
      have hiSub : ki - 2 ^ dr < 2 ^ dr := by omega
      cases hr : MTree.add2 dr dc r (ki - 2 ^ dr) kj δ with
      | dummy => rw [hr] at hs; cases hs
      | val r' =>
        rw [hr] at hs
        obtain rfl := Strict.val.inj hs
        obtain ⟨hwr', hgr'⟩ := mtree_add2_spec dr dc r r' (ki - 2 ^ dr) kj δ hwr hiSub hkj hr
        refine ⟨⟨hwl, hwr'⟩, fun i hi2 j hj => ?_⟩
        by_cases hiB : Nat.ble (Nat.succ i) (2 ^ dr) = true
        · have hiLt2 : i < 2 ^ dr := by have := Nat.ble_eq.mp hiB; omega
          have hne : ki ≠ i := by omega
          change MTree.get 0 dc (if Nat.ble (Nat.succ i) (2 ^ dr) = true then MTree.get (.leaf 0) dr l i else _) j =
            MTree.get 0 dc (if Nat.ble (Nat.succ i) (2 ^ dr) = true then MTree.get (.leaf 0) dr l i else _) j + _
          rw [if_pos hiB, if_pos hiB]
          simp [hne]
        · have hiGe2 : 2 ^ dr ≤ i := by have := mt Nat.ble_eq.mpr hiB; omega
          have hiSub2 : i - 2 ^ dr < 2 ^ dr := by omega
          change MTree.get 0 dc (if Nat.ble (Nat.succ i) (2 ^ dr) = true then _ else MTree.get (.leaf 0) dr r' (i - 2 ^ dr)) j =
            MTree.get 0 dc (if Nat.ble (Nat.succ i) (2 ^ dr) = true then _ else MTree.get (.leaf 0) dr r (i - 2 ^ dr)) j + _
          rw [if_neg hiB, if_neg hiB]
          have hg := hgr' (i - 2 ^ dr) hiSub2 j hj
          have heq : (ki - 2 ^ dr = i - 2 ^ dr) ↔ (ki = i) := by omega
          simp only [heq] at hg
          exact hg

def eqListNatFast : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && eqListNatFast xs ys
  | _, _ => false

private theorem eqListNatFast_eq : ∀ xs ys : List ℕ, eqListNatFast xs ys = decide (xs = ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [eqListNatFast, eqListNatFast_eq xs ys]
    by_cases h1 : x = y <;> by_cases h2 : xs = ys
    · simp [h1, h2]
    · simp [h1, h2]
    · have hb : Nat.beq x y = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h1)
      simp [hb, h1]
    · have hb : Nat.beq x y = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h1)
      simp [hb, h1]

def lookupIdxFast (cacheT : BTree RawWord) (lutT : BTree ℕ) (w : RawWord) : Option ℕ :=
  let sw := fastSort w
  match forceNat (fastCode sw) with
  | .dummy => none
  | .val cd =>
    match forceNat (btreeGetLF lutT cd) with
    | .dummy => none
    | .val j =>
      if Nat.ble (Nat.succ j) 580 && eqListNatFast sw (btreeGetLF cacheT j) then some j else none

private theorem lookupIdxFast_eq (cacheT : BTree RawWord) (lutT : BTree ℕ) (w : RawWord) :
    lookupIdxFast cacheT lutT w = lookupIdx cacheT lutT w := by
  unfold lookupIdxFast lookupIdx
  simp only [forceNat_eq, btreeGetLF_eq, eqListNatFast_eq]
  set sw := fastSort w
  set j := BTree.get lutT (fastCode sw)
  have hble : Nat.ble (Nat.succ j) 580 = decide (j < 580) := by
    by_cases hj : j < 580
    · simp [Nat.ble_eq.mpr (show Nat.succ j ≤ 580 by omega), hj]
    · simp [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp (show ¬ Nat.succ j ≤ 580 by omega)), hj]
  rw [hble, ← Bool.decide_and]

def scatterSym2D (cacheT : BTree RawWord) (lutT : BTree ℕ) (wL wR : RawWord) (δ : ℤ)
    (t : MTree (MTree ℤ)) : Option (MTree (MTree ℤ)) :=
  match δ with
  | .ofNat 0 => some t
  | _ =>
    match lookupIdxFast cacheT lutT wL, lookupIdxFast cacheT lutT wR with
    | some ki, some kj =>
      match MTree.add2 10 10 t ki kj δ with
      | .val t1 =>
        match MTree.add2 10 10 t1 kj ki δ with
        | .val t2 => some t2
        | .dummy => none
      | .dummy => none
    | _, _ => none

private theorem scatterSym2D_spec {lutT : BTree ℕ} {wL wR : RawWord} {δ : ℤ}
    {t t' : MTree (MTree ℤ)}
    (hwf : MTree.WF2 10 10 t)
    (hs : scatterSym2D (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT wL wR δ t = some t') :
    MTree.WF2 10 10 t' ∧
    ∀ i j : N4, MTree.get 0 10 (MTree.get (.leaf 0) 10 t' i.val) j.val =
      MTree.get 0 10 (MTree.get (.leaf 0) 10 t i.val) j.val +
      ((if index4 wL = i ∧ index4 wR = j then δ else 0) +
       (if index4 wL = j ∧ index4 wR = i then δ else 0)) := by
  unfold scatterSym2D at hs
  rw [lookupIdxFast_eq, lookupIdxFast_eq] at hs
  cases δ with
  | ofNat n =>
    cases n with
    | zero =>
      obtain rfl := Option.some.inj hs
      exact ⟨hwf, fun _ _ => by simp⟩
    | succ m =>
      cases hL : lookupIdx (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT wL with
      | none => rw [hL] at hs; cases hs
      | some ki =>
        cases hR : lookupIdx (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT wR with
        | none => rw [hL, hR] at hs; cases hs
        | some kj =>
          rw [hL, hR] at hs; try dsimp only at hs
          obtain ⟨hki, hiEq⟩ := lookupIdx_spec hL
          obtain ⟨hkj, hjEq⟩ := lookupIdx_spec hR
          cases ha1 : MTree.add2 10 10 t ki kj (.ofNat (m + 1)) with
          | dummy => rw [ha1] at hs; cases hs
          | val t1 =>
            rw [ha1] at hs; try dsimp only at hs
            cases ha2 : MTree.add2 10 10 t1 kj ki (.ofNat (m + 1)) with
            | dummy => rw [ha2] at hs; cases hs
            | val t2 =>
              rw [ha2] at hs
              obtain rfl := Option.some.inj hs
              obtain ⟨hwf1, hg1⟩ := mtree_add2_spec 10 10 t t1 ki kj (.ofNat (m + 1)) hwf (by omega) (by omega) ha1
              obtain ⟨hwf2, hg2⟩ := mtree_add2_spec 10 10 t1 t2 kj ki (.ofNat (m + 1)) hwf1 (by omega) (by omega) ha2
              refine ⟨hwf2, fun i j => ?_⟩
              rw [hg2 i.val (by have := i.isLt; omega) j.val (by have := j.isLt; omega),
                  hg1 i.val (by have := i.isLt; omega) j.val (by have := j.isLt; omega), add_assoc]
              have heq1 : (ki = i.val ∧ kj = j.val) ↔ (index4 wL = i ∧ index4 wR = j) := by
                rw [Fin.ext_iff, Fin.ext_iff, hiEq, hjEq]
              have heq2' : (kj = i.val ∧ ki = j.val) ↔ (index4 wL = j ∧ index4 wR = i) := by
                rw [Fin.ext_iff, Fin.ext_iff, hiEq, hjEq]; tauto
              simp only [heq1, heq2']
  | negSucc m =>
    try dsimp only at hs
    cases hL : lookupIdx (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT wL with
    | none => rw [hL] at hs; cases hs
    | some ki =>
      cases hR : lookupIdx (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT wR with
      | none => rw [hL, hR] at hs; cases hs
      | some kj =>
        rw [hL, hR] at hs; try dsimp only at hs
        obtain ⟨hki, hiEq⟩ := lookupIdx_spec hL
        obtain ⟨hkj, hjEq⟩ := lookupIdx_spec hR
        cases ha1 : MTree.add2 10 10 t ki kj (.negSucc m) with
        | dummy => rw [ha1] at hs; cases hs
        | val t1 =>
          rw [ha1] at hs; try dsimp only at hs
          cases ha2 : MTree.add2 10 10 t1 kj ki (.negSucc m) with
          | dummy => rw [ha2] at hs; cases hs
          | val t2 =>
            rw [ha2] at hs
            obtain rfl := Option.some.inj hs
            obtain ⟨hwf1, hg1⟩ := mtree_add2_spec 10 10 t t1 ki kj (.negSucc m) hwf (by omega) (by omega) ha1
            obtain ⟨hwf2, hg2⟩ := mtree_add2_spec 10 10 t1 t2 kj ki (.negSucc m) hwf1 (by omega) (by omega) ha2
            refine ⟨hwf2, fun i j => ?_⟩
            rw [hg2 i.val (by have := i.isLt; omega) j.val (by have := j.isLt; omega),
                hg1 i.val (by have := i.isLt; omega) j.val (by have := j.isLt; omega), add_assoc]
            have heq1 : (ki = i.val ∧ kj = j.val) ↔ (index4 wL = i ∧ index4 wR = j) := by
              rw [Fin.ext_iff, Fin.ext_iff, hiEq, hjEq]
            have heq2' : (kj = i.val ∧ ki = j.val) ↔ (index4 wL = j ∧ index4 wR = i) := by
              rw [Fin.ext_iff, Fin.ext_iff, hiEq, hjEq]; tauto
            simp only [heq1, heq2']

private theorem foldl_range_mtree2 (n : ℕ) (step : ℕ → MTree (MTree ℤ) → Option (MTree (MTree ℤ)))
    (term : ℕ → N4 → N4 → ℤ)
    (hstep : ∀ k < n, ∀ t t', MTree.WF2 10 10 t → step k t = some t' →
      MTree.WF2 10 10 t' ∧ ∀ i j : N4,
        MTree.get 0 10 (MTree.get (.leaf 0) 10 t' i.val) j.val =
          MTree.get 0 10 (MTree.get (.leaf 0) 10 t i.val) j.val + term k i j) :
    ∀ (o : Option (MTree (MTree ℤ))) (tFinal : MTree (MTree ℤ)),
      (List.range n).foldl (fun acc k => acc.bind (step k)) o = some tFinal →
      ∃ t0, o = some t0 ∧ (MTree.WF2 10 10 t0 →
        MTree.WF2 10 10 tFinal ∧
        ∀ i j : N4, MTree.get 0 10 (MTree.get (.leaf 0) 10 tFinal i.val) j.val =
          MTree.get 0 10 (MTree.get (.leaf 0) 10 t0 i.val) j.val + ∑ k ∈ Finset.range n, term k i j) := by
  induction n with
  | zero =>
    intro o tFinal h
    simp only [List.range_zero, List.foldl_nil] at h
    exact ⟨tFinal, h, fun hwf => ⟨hwf, fun _ _ => by simp⟩⟩
  | succ m ih =>
    intro o tFinal h
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    cases hm : (List.range m).foldl (fun acc k => acc.bind (step k)) o with
    | none => rw [hm] at h; simp at h
    | some tMid =>
      rw [hm] at h
      simp only [Option.bind_some] at h
      obtain ⟨t0, ho, hprev⟩ := ih (fun k hk => hstep k (by omega)) o tMid hm
      refine ⟨t0, ho, fun hwf0 => ?_⟩
      obtain ⟨hwfMid, hgetMid⟩ := hprev hwf0
      obtain ⟨hwfFin, hgetFin⟩ := hstep m (by omega) tMid tFinal hwfMid h
      refine ⟨hwfFin, fun i j => ?_⟩
      rw [hgetFin i j, hgetMid i j, Finset.sum_range_succ, add_assoc]

def checkMTree1 : ℕ → MTree ℤ → List ℤ → Strict (Bool × List ℤ)
  | _, _, [] => .val (true, [])
  | 0, .leaf v, x :: xs => .val (eqIntH v x, xs)
  | d + 1, .node l r, xs =>
    match checkMTree1 d l xs with
    | .val (true, mid) => checkMTree1 d r mid
    | .val (false, mid) => .val (false, mid)
    | .dummy => .dummy
  | _, _, xs => .val (false, xs)

private theorem checkMTree1_spec :
    ∀ (d : ℕ) (t : MTree ℤ) (xs rest : List ℤ),
      checkMTree1 d t xs = .val (true, rest) →
      rest = xs.drop (2 ^ d) ∧
      ∀ k < min xs.length (2 ^ d), MTree.get 0 d t k = (xs[k]?).getD 0
  | _, _, [], rest, h => by
    simp only [checkMTree1, Strict.val.injEq, Prod.mk.injEq] at h
    exact ⟨by simp [h.2.symm], fun k hk => by simp at hk⟩
  | 0, .leaf v, x :: xs, rest, h => by
    simp only [checkMTree1, Strict.val.injEq, Prod.mk.injEq] at h
    refine ⟨by simp [h.2.symm], fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    simp [MTree.get, eqIntH_eq h.1]
  | 0, .node _ _, _ :: _, _, h => by simp [checkMTree1] at h
  | _ + 1, .leaf _, _ :: _, _, h => by simp [checkMTree1] at h
  | d + 1, .node l r, x :: xs, rest, h => by
    unfold checkMTree1 at h
    cases hl : checkMTree1 d l (x :: xs) with
    | dummy => rw [hl] at h; cases h
    | val p =>
      rcases p with ⟨bl, mid⟩
      cases bl with
      | false => rw [hl] at h; simp at h
      | true =>
        rw [hl] at h; dsimp only at h
        obtain ⟨hmid, hlGet⟩ := checkMTree1_spec d l (x :: xs) mid hl
        obtain ⟨hrest, hrGet⟩ := checkMTree1_spec d r mid rest h
        have h2d1 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        refine ⟨by rw [hrest, hmid, List.drop_drop, h2d1], fun k hk => ?_⟩
        simp only [MTree.get, nat_pow2_eq, nat_sub_eq]
        by_cases hkB : Nat.ble (Nat.succ k) (2 ^ d) = true
        · rw [if_pos hkB]
          have hkLt : k < 2 ^ d := by have := Nat.ble_eq.mp hkB; omega
          exact hlGet k (by omega)
        · rw [if_neg hkB]
          have hkGe : 2 ^ d ≤ k := by have := mt Nat.ble_eq.mpr hkB; omega
          have hmidLen : mid.length = (x :: xs).length - 2 ^ d := by simp [hmid]
          have hkSub : k - 2 ^ d < min mid.length (2 ^ d) := by omega
          have hg := hrGet (k - 2 ^ d) hkSub
          rw [hmid, List.getElem?_drop, show 2 ^ d + (k - 2 ^ d) = k by omega] at hg
          exact hg

def checkMTree2 : ℕ → ℕ → MTree (MTree ℤ) → List (List ℤ) → Strict (Bool × List (List ℤ))
  | _, _, _, [] => .val (true, [])
  | 0, dc, .leaf rowT, r :: rs =>
    match checkMTree1 dc rowT r with
    | .val (true, _) => .val (true, rs)
    | _ => .val (false, rs)
  | dr + 1, dc, .node l r, rs =>
    match checkMTree2 dr dc l rs with
    | .val (true, mid) => checkMTree2 dr dc r mid
    | .val (false, mid) => .val (false, mid)
    | .dummy => .dummy
  | _, _, _, rs => .val (false, rs)

private theorem checkMTree2_spec :
    ∀ (dr dc : ℕ) (t : MTree (MTree ℤ)) (rs rest : List (List ℤ)),
      checkMTree2 dr dc t rs = .val (true, rest) →
      rest = rs.drop (2 ^ dr) ∧
      ∀ i < min rs.length (2 ^ dr),
        ∀ j < min ((rs[i]?).getD []).length (2 ^ dc),
          MTree.get 0 dc (MTree.get (.leaf 0) dr t i) j = (((rs[i]?).getD [])[j]?).getD 0
  | _, _, _, [], rest, h => by
    simp only [checkMTree2, Strict.val.injEq, Prod.mk.injEq] at h
    exact ⟨by simp [h.2.symm], fun i hi => by simp at hi⟩
  | 0, dc, .leaf rowT, r :: rs, rest, h => by
    unfold checkMTree2 at h
    cases hr : checkMTree1 dc rowT r with
    | dummy => rw [hr] at h; simp at h
    | val p =>
      rcases p with ⟨br, rRest⟩
      cases br with
      | false => rw [hr] at h; simp at h
      | true =>
        rw [hr] at h; simp only [Strict.val.injEq, Prod.mk.injEq] at h
        obtain ⟨_, hrGet⟩ := checkMTree1_spec dc rowT r rRest hr
        refine ⟨by simp [h.2.symm], fun i hi j hj => ?_⟩
        have hi0 : i = 0 := by omega
        subst hi0
        simpa [MTree.get] using hrGet j (by simpa using hj)
  | 0, _, .node _ _, _ :: _, _, h => by simp [checkMTree2] at h
  | _ + 1, _, .leaf _, _ :: _, _, h => by simp [checkMTree2] at h
  | dr + 1, dc, .node l r, r0 :: rs, rest, h => by
    unfold checkMTree2 at h
    cases hl : checkMTree2 dr dc l (r0 :: rs) with
    | dummy => rw [hl] at h; cases h
    | val p =>
      rcases p with ⟨bl, mid⟩
      cases bl with
      | false => rw [hl] at h; simp at h
      | true =>
        rw [hl] at h; dsimp only at h
        obtain ⟨hmid, hlGet⟩ := checkMTree2_spec dr dc l (r0 :: rs) mid hl
        obtain ⟨hrest, hrGet⟩ := checkMTree2_spec dr dc r mid rest h
        have h2d1 : 2 ^ (dr + 1) = 2 ^ dr + 2 ^ dr := by rw [Nat.pow_succ]; omega
        refine ⟨by rw [hrest, hmid, List.drop_drop, h2d1], fun i hi j hj => ?_⟩
        by_cases hiB : Nat.ble (Nat.succ i) (2 ^ dr) = true
        · have hiLt : i < 2 ^ dr := by have := Nat.ble_eq.mp hiB; omega
          change MTree.get 0 dc (if Nat.ble (Nat.succ i) (2 ^ dr) = true then MTree.get (.leaf 0) dr l i else _) j = _
          rw [if_pos hiB]
          exact hlGet i (by omega) j hj
        · have hiGe : 2 ^ dr ≤ i := by have := mt Nat.ble_eq.mpr hiB; omega
          have hmidLen : mid.length = (r0 :: rs).length - 2 ^ dr := by simp [hmid]
          have hrowEq : (mid[i - 2 ^ dr]?).getD [] = ((r0 :: rs)[i]?).getD [] := by
            rw [hmid, List.getElem?_drop, show 2 ^ dr + (i - 2 ^ dr) = i by omega]
          change MTree.get 0 dc (if Nat.ble (Nat.succ i) (2 ^ dr) = true then _ else MTree.get (.leaf 0) dr r (i - 2 ^ dr)) j = _
          rw [if_neg hiB]
          have hg := hrGet (i - 2 ^ dr) (by omega) j (by rw [hrowEq]; exact hj)
          rw [hrowEq] at hg
          exact hg

def checkDetCutSDirect (c : ℕ) (tabU tabCut : FortyBoxArray.Rows) : Bool :=
  let cs := detCols c
  let cols := cs.length
  let cRows := tabCut.toList.map Array.toList
  match forceMatInt (tabU.toList.map Array.toList) with
  | .val uRows =>
    if !(Nat.ble (Nat.succ cols) 256 && Nat.beq cRows.length 580 &&
         cRows.all (fun r => Nat.beq r.length 580) &&
         uRows.all (fun r => Nat.beq r.length cols)) then false
    else
      match strictOfList forceListNat [] 11 Frontier580WordCache.cache.toList,
            strictBuildLutTree,
            strictOfList (fun p : Pair =>
              match forceListNat p.1, forceListNat p.2 with
              | .val a, .val b => .val (a, b)
              | _, _ => .dummy) ([], []) 8 cs,
            strictOfList forceListInt [] 8 (transposeL cols uRows) with
      | .val cacheT, .val lutT, .val colT, .val uColT =>
        let oFin := (List.range cols).foldl (fun acc p => acc.bind fun t =>
          let cp := btreeGetLF colT p
          let up := btreeGetLF uColT p
          (List.range cols).foldl (fun acc2 q => acc2.bind fun t2 =>
            let cq := btreeGetLF colT q
            let g := dotZ up (btreeGetLF uColT q)
            scatterSym2D cacheT lutT (cp.1 ++ cq.2) (cp.2 ++ cq.1) (Int.mul g weightScale) t2) (some t))
          (some (MTree.zero2 10 10))
        match oFin with
        | none => false
        | some cellT =>
          match checkMTree2 10 10 cellT cRows with
          | .val (true, _) => true
          | _ => false
      | _, _, _, _ => false
  | _ => false

private theorem forcePair_eq (p : Pair) :
    (match forceListNat p.1, forceListNat p.2 with
     | .val a, .val b => Strict.val (a, b)
     | _, _ => .dummy) = .val p := by
  rcases p with ⟨a, b⟩
  simp [forceListNat_eq]

theorem detCutS_eq_of_check (c : ℕ) {D : ℕ} (hD : 0 < D)
    {tabU tabCut : FortyBoxArray.Rows}
    (hchk : checkDetCutSDirect c tabU tabCut = true) :
    cutS (detColumns c) D tabU =
      toReal (rationalTable (FortyBoxArray.read tabCut : Matrix N4 N4 ℤ) (denom4 D)) := by
  unfold checkDetCutSDirect at hchk
  rw [forceMatInt_eq] at hchk
  set cs := detCols c
  set cols := cs.length
  set uRows := tabU.toList.map Array.toList
  set cRows := tabCut.toList.map Array.toList
  dsimp only at hchk
  by_cases hrect : (Nat.ble (Nat.succ cols) 256 && Nat.beq cRows.length 580 &&
       cRows.all (fun r => Nat.beq r.length 580) &&
       uRows.all (fun r => Nat.beq r.length cols)) = true
  · rw [hrect] at hchk
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hchk
    rw [strictOfList_eq forceListNat forceListNat_eq,
        strictBuildLutTree_eq,
        strictOfList_eq _ forcePair_eq,
        strictOfList_eq forceListInt forceListInt_eq] at hchk
    try dsimp only at hchk
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true] at hrect
    rcases hrect with ⟨⟨⟨hCols256', hcLen⟩, hcRowLen⟩, huMem⟩
    have hCols256 : cols < 256 := by omega
    set cacheT := BTree.ofList [] 11 Frontier580WordCache.cache.toList
    set colT := BTree.ofList ([], []) 8 cs
    set uColT := BTree.ofList [] 8 (transposeL cols uRows)
    have hIntMul : ∀ x y : ℤ, Int.mul x y = x * y := fun _ _ => rfl
    simp_rw [btreeGetLF_eq, dotZ_eq_dotList, hIntMul] at hchk
    set oFin := (List.range cols).foldl (fun acc p => acc.bind fun t =>
      let cp := BTree.get colT p
      let up := BTree.get uColT p
      (List.range cols).foldl (fun acc2 q => acc2.bind fun t2 =>
        let cq := BTree.get colT q
        let g := dotList up (BTree.get uColT q)
        scatterSym2D cacheT buildLutTree (cp.1 ++ cq.2) (cp.2 ++ cq.1) (g * weightScale) t2) (some t))
      (some (MTree.zero2 10 10))
    cases ho : oFin with
    | none => rw [ho] at hchk; cases hchk
    | some cellT =>
      rw [ho] at hchk
      try dsimp only at hchk
      obtain ⟨t0, ht0, hOuter⟩ := foldl_range_mtree2 cols
        (fun p t =>
          let cp := BTree.get colT p
          let up := BTree.get uColT p
          (List.range cols).foldl (fun acc2 q => acc2.bind fun t2 =>
            let cq := BTree.get colT q
            let g := dotList up (BTree.get uColT q)
            scatterSym2D cacheT buildLutTree (cp.1 ++ cq.2) (cp.2 ++ cq.1) (g * weightScale) t2) (some t))
        (fun p i j => ∑ q ∈ Finset.range cols,
          let cp := BTree.get colT p
          let cq := BTree.get colT q
          ((if index4 (cp.1 ++ cq.2) = i ∧ index4 (cp.2 ++ cq.1) = j then
              dotList (BTree.get uColT p) (BTree.get uColT q) * weightScale else 0) +
           (if index4 (cp.1 ++ cq.2) = j ∧ index4 (cp.2 ++ cq.1) = i then
              dotList (BTree.get uColT p) (BTree.get uColT q) * weightScale else 0)))
        (fun p _ t t' hwf hp => by
          obtain ⟨ti, hti, hInner⟩ := foldl_range_mtree2 cols
            (fun q t2 =>
              let cp := BTree.get colT p
              let cq := BTree.get colT q
              let g := dotList (BTree.get uColT p) (BTree.get uColT q)
              scatterSym2D cacheT buildLutTree (cp.1 ++ cq.2) (cp.2 ++ cq.1) (g * weightScale) t2)
            (fun q i j =>
              let cp := BTree.get colT p
              let cq := BTree.get colT q
              ((if index4 (cp.1 ++ cq.2) = i ∧ index4 (cp.2 ++ cq.1) = j then
                  dotList (BTree.get uColT p) (BTree.get uColT q) * weightScale else 0) +
               (if index4 (cp.1 ++ cq.2) = j ∧ index4 (cp.2 ++ cq.1) = i then
                  dotList (BTree.get uColT p) (BTree.get uColT q) * weightScale else 0)))
            (fun q _ t2 t2' hwf2 hs2 => scatterSym2D_spec hwf2 hs2)
            (some t) t' hp
          obtain rfl := Option.some.inj hti
          exact hInner hwf)
        (some (MTree.zero2 10 10)) cellT ho
      obtain rfl := Option.some.inj ht0
      obtain ⟨_, hCell⟩ := hOuter (mtree_wf_zero2 10 10)
      set rank := uRows.length
      have hRankEq : rank = tabU.size := by simp [rank, uRows]
      have huColLen (p : ℕ) (hp : p < cols) : (BTree.get uColT p).length = rank := by
        have hpT : p < (transposeL cols uRows).length := by rw [transposeL_length cols uRows huMem]; exact hp
        rw [BTree.get_ofList [] 8 _ p (by omega), List.getElem?_eq_getElem hpT, Option.getD_some]
        exact transposeL_mem_length cols uRows huMem _ (List.getElem_mem hpT)
      have huColGet (p : Fin cols) (r : Fin rank) :
          ((BTree.get uColT p.val)[r.val]?).getD 0 = coord tabU r.val p.val := by
        have hpT : p.val < (transposeL cols uRows).length := by rw [transposeL_length cols uRows huMem]; exact p.isLt
        rw [BTree.get_ofList [] 8 _ p.val (by omega), List.getElem?_eq_getElem hpT, Option.getD_some]
        have htd := transposeL_getD cols uRows huMem r.val p.val
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpT, Option.getD_some] at htd
        rw [htd]
        have hr' : r.val < tabU.toList.length := by simpa [rank, uRows] using r.isLt
        have hrSz : r.val < tabU.size := by omega
        simp [uRows, List.getElem?_map, List.getElem?_eq_getElem hr', Array.getElem?_eq_getElem hrSz, coord, Array.getElem?_toList]
      have hGramCol (p q : Fin cols) :
          dotList (BTree.get uColT p.val) (BTree.get uColT q.val) = intGram tabU p.val q.val := by
        rw [dotList_eq_sum _ _ rank (huColLen p.val p.isLt) (huColLen q.val q.isLt)]
        have hgr : intGram tabU p.val q.val = ∑ r : Fin rank, coord tabU r.val p.val * coord tabU r.val q.val := by
          rw [gram_int, ← Fin.sum_congr' _ hRankEq.symm]; rfl
        rw [hgr]
        apply Finset.sum_congr rfl; intro r _
        rw [huColGet p r, huColGet q r]
      let eC : Fin cols ≃ Fin (detColumns c).length := finCongr (by rw [detColumns_eq])
      have hColGet (p : Fin cols) : BTree.get colT p.val = (detColumns c).get (eC p) := by
        rw [BTree.get_ofList ([], []) 8 _ p.val (by omega), List.getElem?_eq_getElem p.isLt, Option.getD_some]
        have hq : (detColumns c)[p.val]? = cs[p.val]? := by rw [detColumns_eq]
        have hp1 : p.val < (detColumns c).length := by rw [detColumns_eq]; exact p.isLt
        rw [List.getElem?_eq_getElem hp1, List.getElem?_eq_getElem p.isLt] at hq
        have he := Option.some.inj hq
        have hpv : (eC p).val = p.val := rfl
        simp only [List.get_eq_getElem, hpv, he]
      have hSumIcell (i j : N4) :
          (∑ p ∈ Finset.range cols, ∑ q ∈ Finset.range cols,
            let cp := BTree.get colT p
            let cq := BTree.get colT q
            if index4 (cp.1 ++ cq.2) = i ∧ index4 (cp.2 ++ cq.1) = j then
              dotList (BTree.get uColT p) (BTree.get uColT q) * weightScale else 0) =
          icell4 (iexpand4 (detColumns c) tabU cutTerms izero4) i j := by
        rw [icell4_iexpand, icell4_izero, zero_add]
        simp_rw [Finset.sum_range]
        rw [← Equiv.sum_comp eC]
        simp_rw [← Equiv.sum_comp eC]
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        rw [hColGet p, hColGet q, hGramCol p q]
        have hpv : (eC p).val = p.val := rfl
        have hqv : (eC q).val = q.val := rfl
        rw [hpv, hqv]
        simp only [cutTerms, Frontier318.plusPair, Frontier318.swap, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, intWeight_one]
        rw [index4_perm (List.perm_append_comm (l₁ := ((detColumns c).get (eC p)).2) (l₂ := ((detColumns c).get (eC q)).1))]
        split_ifs <;> ring
      have hCellSym (i j : N4) :
          MTree.get 0 10 (MTree.get (.leaf 0) 10 cellT i.val) j.val =
            symInt4 (iexpand4 (detColumns c) tabU cutTerms izero4) i j := by
        rw [hCell i j, mtree_get_zero2, zero_add]
        simp_rw [Finset.sum_add_distrib]
        rw [hSumIcell i j, hSumIcell j i]
        rfl
      cases hm2 : checkMTree2 10 10 cellT cRows with
      | dummy => rw [hm2] at hchk; cases hchk
      | val pm =>
        rcases pm with ⟨bm, rRest⟩
        cases bm with
        | false => rw [hm2] at hchk; cases hchk
        | true =>
          obtain ⟨_, hmGet⟩ := checkMTree2_spec 10 10 cellT cRows rRest hm2
          ext i j
          rw [cutS_symInt_eq (detColumns c) hD tabU i j]
          have hiC : i.val < cRows.length := by rw [hcLen]; exact i.isLt
          have hriLen : ((cRows[i.val]?).getD []).length = 580 := by
            rw [List.getElem?_eq_getElem hiC, Option.getD_some]
            exact hcRowLen _ (List.getElem_mem hiC)
          have hCij : (((cRows[i.val]?).getD [])[j.val]?).getD 0 =
              symInt4 (iexpand4 (detColumns c) tabU cutTerms izero4) i j := by
            rw [← hCellSym i j, hmGet i.val (by rw [hcLen]; have := i.isLt; omega) j.val (by rw [hriLen]; have := j.isLt; omega)]
          have hCRead : (FortyBoxArray.read tabCut : Matrix N4 N4 ℤ) i j = (((cRows[i.val]?).getD [])[j.val]?).getD 0 := by
            simp only [FortyBoxArray.read, get_eq_getDH, cRows, List.getD_eq_getElem?_getD]
          simp [toReal, rationalTable, hCRead, hCij, Rat.cast_div, Rat.cast_intCast]
  · have hrectF := Bool.eq_false_iff.mpr hrect
    dsimp only [cols] at hrectF
    rw [hrectF] at hchk
    cases hchk

/-! ### 4. Fast integer-cleared `rewardConst` evaluator (`rewardSum_eq_of_check`) -/

def evalRewardTotals (gRows cRows vRows : List (List ℤ)) : List (List ℤ) → ℤ × ℤ
  | [] => (.ofNat 0, .ofNat 0)
  | uRow :: uRest =>
    let wVec : List ℤ := vRows.map (fun vr => dotZ vr uRow)
    let cuVec : List ℤ := cRows.map (fun cr => dotZ cr uRow)
    let gwVec : List ℤ := gRows.map (fun gr => dotZ gr wVec)
    let t1 := dotZ wVec cuVec
    let t2 := dotZ wVec gwVec
    let p := evalRewardTotals gRows cRows vRows uRest
    (Int.add t1 p.1, Int.add t2 p.2)

def checkRewardDirect (ncols : ℕ) (tabG tabC tabV tabU : FortyBoxArray.Rows)
    (dU dV dG dC cNum cDen : ℤ) : Bool :=
  match forceMatInt (tabG.toList.map Array.toList),
        forceMatInt (tabC.toList.map Array.toList),
        forceMatInt (tabV.toList.map Array.toList),
        forceMatInt (tabU.toList.map Array.toList) with
  | .val gRows, .val cRows, .val vRows, .val uRows =>
    if !(decide (gRows.length = 6) && decide (cRows.length = 6) && decide (vRows.length = 6) &&
         gRows.all (fun r => decide (r.length = 6)) &&
         cRows.all (fun r => decide (r.length = ncols)) &&
         vRows.all (fun r => decide (r.length = ncols)) &&
         uRows.all (fun r => decide (r.length = ncols))) then false
    else
      let tot := evalRewardTotals gRows cRows vRows uRows
      let lhs := Int.mul cDen (Int.sub (Int.mul (Int.mul (Int.mul (.ofNat 2) tot.1) dV) dG) (Int.mul tot.2 dC))
      let rhs := Int.mul cNum (Int.mul (Int.mul (Int.mul (Int.mul (Int.mul dV dV) dG) dC) dU) dU)
      eqIntH lhs rhs
  | _, _, _, _ => false

private theorem dotList_fin {n : ℕ} (xs ys : List ℤ) (hx : xs.length = n) (hy : ys.length = n) :
    dotZ xs ys = ∑ k : Fin n, (xs[k.val]?.getD 0) * (ys[k.val]?.getD 0) := by
  rw [dotZ_eq_dotList]
  exact dotList_eq_sum xs ys n hx hy

private theorem evalRewardTotals_spec (ncols : ℕ) (gRows cRows vRows : List (List ℤ))
    (hgL : gRows.length = 6) (hcL : cRows.length = 6) (hvL : vRows.length = 6)
    (hgM : ∀ r ∈ gRows, r.length = 6)
    (hcM : ∀ r ∈ cRows, r.length = ncols)
    (hvM : ∀ r ∈ vRows, r.length = ncols) :
    ∀ uRows : List (List ℤ), (∀ u ∈ uRows, u.length = ncols) →
      (evalRewardTotals gRows cRows vRows uRows).1 =
        ((List.range uRows.length).map (fun r =>
          let u := (uRows[r]?).getD []
          ∑ j : Fin 6,
            (∑ k : Fin ncols, (((vRows[j.val]?).getD [])[k.val]?).getD 0 * (u[k.val]?).getD 0) *
            (∑ k : Fin ncols, (((cRows[j.val]?).getD [])[k.val]?).getD 0 * (u[k.val]?).getD 0))).sum ∧
      (evalRewardTotals gRows cRows vRows uRows).2 =
        ((List.range uRows.length).map (fun r =>
          let u := (uRows[r]?).getD []
          ∑ i : Fin 6, ∑ j : Fin 6,
            (∑ k : Fin ncols, (((vRows[i.val]?).getD [])[k.val]?).getD 0 * (u[k.val]?).getD 0) *
            (((gRows[i.val]?).getD [])[j.val]?).getD 0 *
            (∑ k : Fin ncols, (((vRows[j.val]?).getD [])[k.val]?).getD 0 * (u[k.val]?).getD 0))).sum
  | [], _ => ⟨rfl, rfl⟩
  | uRow :: uRest, huM => by
    have huLen : uRow.length = ncols := huM uRow (by simp)
    obtain ⟨ih1, ih2⟩ := evalRewardTotals_spec ncols gRows cRows vRows hgL hcL hvL hgM hcM hvM uRest
      (fun u hu => huM u (List.mem_cons_of_mem _ hu))
    unfold evalRewardTotals
    set wVec : List ℤ := vRows.map (fun vr => dotZ vr uRow)
    set cuVec : List ℤ := cRows.map (fun cr => dotZ cr uRow)
    set gwVec : List ℤ := gRows.map (fun gr => dotZ gr wVec)
    have hwL : wVec.length = 6 := by simp [wVec, hvL]
    have hcuL : cuVec.length = 6 := by simp [cuVec, hcL]
    have hgwL : gwVec.length = 6 := by simp [gwVec, hgL]
    have hwGet (j : Fin 6) : (wVec[j.val]?).getD 0 =
        ∑ k : Fin ncols, (((vRows[j.val]?).getD [])[k.val]?).getD 0 * (uRow[k.val]?).getD 0 := by
      have hj : j.val < vRows.length := by omega
      simp only [wVec, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
      exact dotList_fin _ _ (hvM _ (List.getElem_mem hj)) huLen
    have hcuGet (j : Fin 6) : (cuVec[j.val]?).getD 0 =
        ∑ k : Fin ncols, (((cRows[j.val]?).getD [])[k.val]?).getD 0 * (uRow[k.val]?).getD 0 := by
      have hj : j.val < cRows.length := by omega
      simp only [cuVec, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
      exact dotList_fin _ _ (hcM _ (List.getElem_mem hj)) huLen
    have hgwGet (i : Fin 6) : (gwVec[i.val]?).getD 0 =
        ∑ j : Fin 6, (((gRows[i.val]?).getD [])[j.val]?).getD 0 * (wVec[j.val]?).getD 0 := by
      have hi : i.val < gRows.length := by omega
      simp only [gwVec, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
      exact dotList_fin _ _ (hgM _ (List.getElem_mem hi)) hwL
    dsimp only
    rw [ih1, ih2]
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
    constructor
    · congr 1
      rw [dotList_fin wVec cuVec hwL hcuL]
      apply Finset.sum_congr rfl; intro j _
      rw [hwGet j, hcuGet j]
    · congr 1
      rw [dotList_fin wVec gwVec hwL hgwL]
      apply Finset.sum_congr rfl; intro i _
      rw [hgwGet i, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [hwGet i, hwGet j]
      ring

theorem rewardSum_fin_eq_of_check {ncols : ℕ}
    {tabG tabC tabV tabU : FortyBoxArray.Rows}
    {D : ℕ} {dV dG dC cNum cDen : ℤ}
    (hD : 0 < D) (hdV : 0 < dV) (hdG : 0 < dG) (hdC : 0 < dC) (hcDen : 0 < cDen)
    {G : Matrix (Fin 6) (Fin 6) ℝ} {C V : Matrix (Fin 6) (Fin ncols) ℝ}
    (hG : G = toReal (rationalTable (FortyBoxArray.read tabG : Matrix (Fin 6) (Fin 6) ℤ) dG))
    (hC : C = toReal (rationalTable (FortyBoxArray.read tabC : Matrix (Fin 6) (Fin ncols) ℤ) dC))
    (hV : V = toReal (rationalTable (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) dV))
    (hchk : checkRewardDirect ncols tabG tabC tabV tabU (D : ℤ) dV dG dC cNum cDen = true) :
    (∑ r : Fin tabU.size, rewardConst G C V (rowR D tabU ncols r)) = (cNum : ℝ) / (cDen : ℝ) := by
  unfold checkRewardDirect at hchk
  rw [forceMatInt_eq, forceMatInt_eq, forceMatInt_eq, forceMatInt_eq] at hchk
  set gRows := tabG.toList.map Array.toList
  set cRows := tabC.toList.map Array.toList
  set vRows := tabV.toList.map Array.toList
  set uRows := tabU.toList.map Array.toList
  dsimp only at hchk
  by_cases hrect : (decide (gRows.length = 6) && decide (cRows.length = 6) && decide (vRows.length = 6) &&
       gRows.all (fun r => decide (r.length = 6)) &&
       cRows.all (fun r => decide (r.length = ncols)) &&
       vRows.all (fun r => decide (r.length = ncols)) &&
       uRows.all (fun r => decide (r.length = ncols))) = true
  · rw [hrect] at hchk
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hchk
    have heqInt := eqIntH_eq hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrect
    rcases hrect with ⟨⟨⟨⟨⟨⟨hgL, hcL⟩, hvL⟩, hgM⟩, hcM⟩, hvM⟩, huM⟩
    obtain ⟨ht1, ht2⟩ := evalRewardTotals_spec ncols gRows cRows vRows hgL hcL hvL hgM hcM hvM uRows huM
    set tot := evalRewardTotals gRows cRows vRows uRows
    have huSz : uRows.length = tabU.size := by simp [uRows]
    rw [huSz, list_range_sum tabU.size] at ht1 ht2
    have hReadG (i j : Fin 6) : (((gRows[i.val]?).getD [])[j.val]?).getD 0 = (FortyBoxArray.read tabG : Matrix (Fin 6) (Fin 6) ℤ) i j := by
      simp only [FortyBoxArray.read, get_eq_getDH, gRows, List.getD_eq_getElem?_getD]
    have hReadC (j : Fin 6) (k : Fin ncols) : (((cRows[j.val]?).getD [])[k.val]?).getD 0 = (FortyBoxArray.read tabC : Matrix (Fin 6) (Fin ncols) ℤ) j k := by
      simp only [FortyBoxArray.read, get_eq_getDH, cRows, List.getD_eq_getElem?_getD]
    have hReadV (j : Fin 6) (k : Fin ncols) : (((vRows[j.val]?).getD [])[k.val]?).getD 0 = (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) j k := by
      simp only [FortyBoxArray.read, get_eq_getDH, vRows, List.getD_eq_getElem?_getD]
    have hReadU (r : Fin tabU.size) (k : Fin ncols) : (((uRows[r.val]?).getD [])[k.val]?).getD 0 = coord tabU r.val k.val := by
      have hr' : r.val < tabU.toList.length := by simpa using r.isLt
      simp [uRows, List.getElem?_map, List.getElem?_eq_getElem hr', coord, Array.getElem?_eq_getElem r.isLt, Array.getElem?_toList]
    have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have hdV0 : (dV : ℝ) ≠ 0 := by exact_mod_cast hdV.ne'
    have hdG0 : (dG : ℝ) ≠ 0 := by exact_mod_cast hdG.ne'
    have hdC0 : (dC : ℝ) ≠ 0 := by exact_mod_cast hdC.ne'
    have hcDen0 : (cDen : ℝ) ≠ 0 := by exact_mod_cast hcDen.ne'
    have hRow (r : Fin tabU.size) :
        rewardConst G C V (rowR D tabU ncols r) =
          (2 * ((∑ j : Fin 6,
              (∑ k : Fin ncols, (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) j k * coord tabU r.val k.val) *
              (∑ k : Fin ncols, (FortyBoxArray.read tabC : Matrix (Fin 6) (Fin ncols) ℤ) j k * coord tabU r.val k.val) : ℤ) : ℝ)) /
            ((dV : ℝ) * (dC : ℝ) * (D : ℝ) * (D : ℝ)) -
          (((∑ i : Fin 6, ∑ j : Fin 6,
              (∑ k : Fin ncols, (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) i k * coord tabU r.val k.val) *
              (FortyBoxArray.read tabG : Matrix (Fin 6) (Fin 6) ℤ) i j *
              (∑ k : Fin ncols, (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) j k * coord tabU r.val k.val) : ℤ) : ℝ)) /
            ((dV : ℝ) * (dV : ℝ) * (dG : ℝ) * (D : ℝ) * (D : ℝ)) := by
      unfold rewardConst FortyBoxProjection.form
      rw [hG, hC, hV]
      have hmulV (j : Fin 6) : (toReal (rationalTable (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) dV) *ᵥ rowR D tabU ncols r) j =
          ((∑ k : Fin ncols, (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) j k * coord tabU r.val k.val : ℤ) : ℝ) / ((dV : ℝ) * (D : ℝ)) := by
        simp only [Matrix.mulVec, dotProduct, toReal, rationalTable, rowR, rowCoeff,
          Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Int.cast_sum, Int.cast_mul, Finset.sum_div]
        apply Finset.sum_congr rfl; intro k _; ring
      have hmulC (i : Fin 6) :
          (∑ k : Fin ncols, rowR D tabU ncols r k *
            toReal (rationalTable (FortyBoxArray.read tabC : Matrix (Fin 6) (Fin ncols) ℤ) dC) i k) =
          ((∑ k : Fin ncols, (FortyBoxArray.read tabC : Matrix (Fin 6) (Fin ncols) ℤ) i k * coord tabU r.val k.val : ℤ) : ℝ) / ((dC : ℝ) * (D : ℝ)) := by
        rw [Int.cast_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro k _
        simp only [toReal, rationalTable, rowR, rowCoeff, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Int.cast_mul]
        ring
      have hterm1 : (∑ i : Fin 6, ∑ j : Fin ncols,
          (toReal (rationalTable (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) dV) *ᵥ rowR D tabU ncols r) i *
          rowR D tabU ncols r j *
          toReal (rationalTable (FortyBoxArray.read tabC : Matrix (Fin 6) (Fin ncols) ℤ) dC) i j) =
          (((∑ j : Fin 6,
              (∑ k : Fin ncols, (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) j k * coord tabU r.val k.val) *
              (∑ k : Fin ncols, (FortyBoxArray.read tabC : Matrix (Fin 6) (Fin ncols) ℤ) j k * coord tabU r.val k.val) : ℤ) : ℝ)) /
            ((dV : ℝ) * (dC : ℝ) * (D : ℝ) * (D : ℝ)) := by
        rw [Int.cast_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _
        have hpull : (∑ j : Fin ncols,
            (toReal (rationalTable (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) dV) *ᵥ rowR D tabU ncols r) i *
            rowR D tabU ncols r j *
            toReal (rationalTable (FortyBoxArray.read tabC : Matrix (Fin 6) (Fin ncols) ℤ) dC) i j) =
            (toReal (rationalTable (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) dV) *ᵥ rowR D tabU ncols r) i *
            (∑ j : Fin ncols, rowR D tabU ncols r j *
              toReal (rationalTable (FortyBoxArray.read tabC : Matrix (Fin 6) (Fin ncols) ℤ) dC) i j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [hpull, hmulV i, hmulC i, Int.cast_mul]
        ring
      have hterm2 : (∑ i : Fin 6, ∑ j : Fin 6,
          (toReal (rationalTable (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) dV) *ᵥ rowR D tabU ncols r) i *
          (toReal (rationalTable (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) dV) *ᵥ rowR D tabU ncols r) j *
          toReal (rationalTable (FortyBoxArray.read tabG : Matrix (Fin 6) (Fin 6) ℤ) dG) i j) =
          (((∑ i : Fin 6, ∑ j : Fin 6,
              (∑ k : Fin ncols, (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) i k * coord tabU r.val k.val) *
              (FortyBoxArray.read tabG : Matrix (Fin 6) (Fin 6) ℤ) i j *
              (∑ k : Fin ncols, (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) j k * coord tabU r.val k.val) : ℤ) : ℝ)) /
            ((dV : ℝ) * (dV : ℝ) * (dG : ℝ) * (D : ℝ) * (D : ℝ)) := by
        rw [Int.cast_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _
        rw [Int.cast_sum, Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _
        rw [hmulV i, hmulV j]
        simp only [toReal, rationalTable, Rat.cast_div, Rat.cast_intCast, Int.cast_mul]
        ring
      rw [hterm1, hterm2]
      ring
    simp_rw [hRow, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    have ht1R : (tot.1 : ℝ) = ∑ r : Fin tabU.size,
        ((∑ j : Fin 6,
            (∑ k : Fin ncols, (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) j k * coord tabU r.val k.val) *
            (∑ k : Fin ncols, (FortyBoxArray.read tabC : Matrix (Fin 6) (Fin ncols) ℤ) j k * coord tabU r.val k.val) : ℤ) : ℝ) := by
      rw [ht1, Int.cast_sum]
      apply Finset.sum_congr rfl; intro r _
      congr 1
      apply Finset.sum_congr rfl; intro j _
      simp_rw [hReadV, hReadC, hReadU]
    have ht2R : (tot.2 : ℝ) = ∑ r : Fin tabU.size,
        ((∑ i : Fin 6, ∑ j : Fin 6,
            (∑ k : Fin ncols, (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) i k * coord tabU r.val k.val) *
            (FortyBoxArray.read tabG : Matrix (Fin 6) (Fin 6) ℤ) i j *
            (∑ k : Fin ncols, (FortyBoxArray.read tabV : Matrix (Fin 6) (Fin ncols) ℤ) j k * coord tabU r.val k.val) : ℤ) : ℝ) := by
      rw [ht2, Int.cast_sum]
      apply Finset.sum_congr rfl; intro r _
      congr 1
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      simp_rw [hReadV, hReadG, hReadU]
    rw [← ht1R, ← ht2R]
    have heqR : (cDen : ℝ) * (2 * (tot.1 : ℝ) * (dV : ℝ) * (dG : ℝ) - (tot.2 : ℝ) * (dC : ℝ)) =
        (cNum : ℝ) * ((dV : ℝ) * (dV : ℝ) * (dG : ℝ) * (dC : ℝ) * (D : ℝ) * (D : ℝ)) := by
      exact_mod_cast heqInt
    field_simp
    linarith
  · rw [Bool.eq_false_iff.mpr hrect] at hchk
    cases hchk

/- Bridge from `N4 ⊕ Fin F` BEN reward to `Fin (580 + F)` `rewardSum_fin_eq_of_check` -/
def benColEquiv (F : ℕ) : (N4 ⊕ Fin F) ≃ Fin (580 + F) :=
  finSumFinEquiv

def matToSum (F : ℕ) (M : Matrix (Fin 6) (Fin (580 + F)) ℝ) : Matrix (Fin 6) (N4 ⊕ Fin F) ℝ :=
  fun j x => M j (benColEquiv F x)

theorem benRowR_equiv (D : ℕ) (tabU : FortyBoxArray.Rows) (F : ℕ) (r : Fin tabU.size) (x : N4 ⊕ Fin F) :
    benRowR D tabU F r x = rowR D tabU (580 + F) r (benColEquiv F x) := by
  cases x with
  | inl i => simp [benRowR, rowR, benColEquiv]
  | inr f => simp [benRowR, rowR, benColEquiv]

theorem rewardConst_ben_eq_fin (F : ℕ) (G : Matrix (Fin 6) (Fin 6) ℝ)
    (C V : Matrix (Fin 6) (Fin (580 + F)) ℝ) (D : ℕ) (tabU : FortyBoxArray.Rows) (r : Fin tabU.size) :
    rewardConst G (matToSum F C) (matToSum F V) (benRowR D tabU F r) =
      rewardConst G C V (rowR D tabU (580 + F) r) := by
  unfold rewardConst FortyBoxProjection.form
  have hmv (j : Fin 6) : (matToSum F V *ᵥ benRowR D tabU F r) j = (V *ᵥ rowR D tabU (580 + F) r) j := by
    simp only [Matrix.mulVec, dotProduct, matToSum, benRowR_equiv]
    exact Equiv.sum_comp (benColEquiv F) (fun k => V j k * rowR D tabU (580 + F) r k)
  simp_rw [hmv]
  congr 1; congr 1
  apply Finset.sum_congr rfl; intro j _
  simp only [matToSum, benRowR_equiv]
  exact Equiv.sum_comp (benColEquiv F) (fun k => (V *ᵥ rowR D tabU (580 + F) r) j * rowR D tabU (580 + F) r k * C j k)

#print axioms benSW_eq_of_slices
#print axioms detCutS_eq_of_check
#print axioms rewardSum_fin_eq_of_check
#print axioms rewardConst_ben_eq_fin
end FrontierPriceShort5
