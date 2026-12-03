/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Strict evaluation helpers, word lookup, and the four scatter passes of the LF block checker.
   Degree-four port (580 words) of part of `FrontierPriceLF`. -/
import Frontier580LFPieces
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

/-! ### 4. O(log N4) word lookup and direct `BTree` scatter passes -/

inductive Strict (α : Type) where
  | val (x : α)
  | dummy

def forceNat : ℕ → Strict ℕ
  | 0 => .val 0
  | .succ k => .val (.succ k)

theorem forceNat_eq (n : ℕ) : forceNat n = .val n := by
  cases n <;> rfl

def forceInt : ℤ → Strict ℤ
  | .ofNat n => match forceNat n with | .val m => .val (.ofNat m) | .dummy => .dummy
  | .negSucc n => match forceNat n with | .val m => .val (.negSucc m) | .dummy => .dummy

theorem forceInt_eq (x : ℤ) : forceInt x = .val x := by
  cases x with
  | ofNat n => simp [forceInt, forceNat_eq]
  | negSucc n => simp [forceInt, forceNat_eq]

def forceBool : Bool → Strict Bool
  | false => .val false
  | true => .val true

theorem forceBool_eq (b : Bool) : forceBool b = .val b := by
  cases b <;> rfl

def forceListNat : List ℕ → Strict (List ℕ)
  | [] => .val []
  | x :: xs =>
    match forceNat x with
    | .val x' => match forceListNat xs with | .val xs' => .val (x' :: xs') | .dummy => .dummy
    | .dummy => .dummy

theorem forceListNat_eq : ∀ l : List ℕ, forceListNat l = .val l
  | [] => rfl
  | _ :: xs => by simp [forceListNat, forceNat_eq, forceListNat_eq xs]

def forceListInt : List ℤ → Strict (List ℤ)
  | [] => .val []
  | x :: xs =>
    match forceInt x with
    | .val x' => match forceListInt xs with | .val xs' => .val (x' :: xs') | .dummy => .dummy
    | .dummy => .dummy

theorem forceListInt_eq : ∀ l : List ℤ, forceListInt l = .val l
  | [] => rfl
  | _ :: xs => by simp [forceListInt, forceInt_eq, forceListInt_eq xs]

def strictSplitEvenOdd {α : Type} : List α → Strict (List α × List α)
  | [] => .val ([], [])
  | [x] => .val ([x], [])
  | x :: y :: rest =>
    match strictSplitEvenOdd rest with
    | .val (ev, od) => .val (x :: ev, y :: od)
    | .dummy => .dummy

theorem strictSplitEvenOdd_eq {α : Type} : ∀ l : List α,
    strictSplitEvenOdd l = .val (splitEvenOdd l)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by simp [strictSplitEvenOdd, strictSplitEvenOdd_eq rest, splitEvenOdd]

def strictOfList {α : Type} (fe : α → Strict α) (dflt : α) : ℕ → List α → Strict (BTree α)
  | 0, l =>
    match fe (l.headD dflt) with
    | .val v => .val (.leaf v)
    | .dummy => .dummy
  | d + 1, l =>
    match strictSplitEvenOdd l with
    | .val (ev, od) =>
      match strictOfList fe dflt d ev with
      | .val tl =>
        match strictOfList fe dflt d od with
        | .val tr => .val (.node tl tr)
        | .dummy => .dummy
      | .dummy => .dummy
    | .dummy => .dummy

theorem strictOfList_eq {α : Type} (fe : α → Strict α) (hfe : ∀ x, fe x = .val x) (dflt : α) :
    ∀ (d : ℕ) (l : List α), strictOfList fe dflt d l = .val (BTree.ofList dflt d l)
  | 0, l => by simp [strictOfList, BTree.ofList, hfe]
  | d + 1, l => by simp [strictOfList, strictSplitEvenOdd_eq, strictOfList_eq fe hfe dflt d, BTree.ofList]

def forceBTreeInt : BTree ℤ → Strict (BTree ℤ)
  | .leaf v => match forceInt v with | .val v' => .val (.leaf v') | .dummy => .dummy
  | .node l r =>
    match forceBTreeInt l with
    | .val l' => match forceBTreeInt r with | .val r' => .val (.node l' r') | .dummy => .dummy
    | .dummy => .dummy

theorem forceBTreeInt_eq : ∀ t : BTree ℤ, forceBTreeInt t = .val t
  | .leaf v => by simp [forceBTreeInt, forceInt_eq]
  | .node l r => by simp [forceBTreeInt, forceBTreeInt_eq l, forceBTreeInt_eq r]

def strictAddInt : ℕ → BTree ℤ → ℕ → ℤ → Strict (BTree ℤ)
  | 0, .leaf v, _, δ =>
    match forceInt (v + δ) with
    | .val s => .val (.leaf s)
    | .dummy => .dummy
  | d + 1, .node l r, k, δ =>
    if k % 2 = 0 then
      match strictAddInt d l (k / 2) δ with
      | .val tl => .val (.node tl r)
      | .dummy => .dummy
    else
      match strictAddInt d r (k / 2) δ with
      | .val tr => .val (.node l tr)
      | .dummy => .dummy
  | _, t, _, _ => .val t

theorem strictAddInt_eq : ∀ (d : ℕ) (t : BTree ℤ) (k : ℕ) (δ : ℤ),
    strictAddInt d t k δ = .val (BTree.addInt d t k δ)
  | 0, .leaf v, _, δ => by simp [strictAddInt, BTree.addInt, forceInt_eq]
  | 0, .node _ _, _, _ => rfl
  | _ + 1, .leaf _, _, _ => rfl
  | d + 1, .node l r, k, δ => by
    simp only [strictAddInt, BTree.addInt]
    split_ifs <;> simp [strictAddInt_eq d]

def BTree.zeroNat : ℕ → BTree ℕ
  | 0 => .leaf 0
  | d + 1 => let z := BTree.zeroNat d; .node z z

def strictZeroNat : ℕ → Strict (BTree ℕ)
  | 0 => .val (.leaf 0)
  | d + 1 => match strictZeroNat d with | .val z => .val (.node z z) | .dummy => .dummy

theorem strictZeroNat_eq : ∀ d : ℕ, strictZeroNat d = .val (BTree.zeroNat d)
  | 0 => rfl
  | d + 1 => by simp [strictZeroNat, strictZeroNat_eq d, BTree.zeroNat]

def BTree.setNat : ℕ → BTree ℕ → ℕ → ℕ → BTree ℕ
  | 0, .leaf _, _, v => .leaf v
  | d + 1, .node l r, k, v =>
    if k % 2 = 0 then .node (BTree.setNat d l (k / 2) v) r
    else .node l (BTree.setNat d r (k / 2) v)
  | _, t, _, _ => t

def strictSetNat : ℕ → BTree ℕ → ℕ → ℕ → Strict (BTree ℕ)
  | 0, .leaf _, _, v => match forceNat v with | .val v' => .val (.leaf v') | .dummy => .dummy
  | d + 1, .node l r, k, v =>
    if k % 2 = 0 then
      match strictSetNat d l (k / 2) v with | .val tl => .val (.node tl r) | .dummy => .dummy
    else
      match strictSetNat d r (k / 2) v with | .val tr => .val (.node l tr) | .dummy => .dummy
  | _, t, _, _ => .val t

theorem strictSetNat_eq : ∀ (d : ℕ) (t : BTree ℕ) (k v : ℕ),
    strictSetNat d t k v = .val (BTree.setNat d t k v)
  | 0, .leaf _, _, v => by simp [strictSetNat, BTree.setNat, forceNat_eq]
  | 0, .node _ _, _, _ => rfl
  | _ + 1, .leaf _, _, _ => rfl
  | d + 1, .node l r, k, v => by
    simp only [strictSetNat, BTree.setNat]
    split_ifs <;> simp [strictSetNat_eq d]

def buildLutAux : List RawWord → ℕ → BTree ℕ → BTree ℕ
  | [], _, t => t
  | w :: ws, i, t => buildLutAux ws (i + 1) (BTree.setNat 18 t (fastCode w) i)

def strictBuildLutAux : List RawWord → ℕ → BTree ℕ → Strict (BTree ℕ)
  | [], _, t => .val t
  | w :: ws, i, t =>
    match forceNat (fastCode w), forceNat (i + 1) with
    | .val c, .val i' =>
      match strictSetNat 18 t c i with
      | .val t' => strictBuildLutAux ws i' t'
      | .dummy => .dummy
    | _, _ => .dummy

theorem strictBuildLutAux_eq : ∀ (ws : List RawWord) (i : ℕ) (t : BTree ℕ),
    strictBuildLutAux ws i t = .val (buildLutAux ws i t)
  | [], _, _ => rfl
  | w :: ws, i, t => by
    simp [strictBuildLutAux, forceNat_eq, strictSetNat_eq, strictBuildLutAux_eq ws, buildLutAux]

def buildLutTree : BTree ℕ :=
  buildLutAux Frontier580WordCache.cache.toList 0 (BTree.zeroNat 18)

def strictBuildLutTree : Strict (BTree ℕ) :=
  match strictZeroNat 18 with
  | .val z => strictBuildLutAux Frontier580WordCache.cache.toList 0 z
  | .dummy => .dummy

theorem strictBuildLutTree_eq : strictBuildLutTree = .val buildLutTree := by
  simp [strictBuildLutTree, strictZeroNat_eq, strictBuildLutAux_eq, buildLutTree]

abbrev ColInfo := ℕ × Bool × ℕ × RawWord × ℤ

def colInfoDflt : ColInfo := (0, false, 0, [], 0)

def forceColInfo : ColInfo → Strict ColInfo
  | (a, anti, wi, w, xv) =>
    match forceNat a, forceBool anti, forceNat wi, forceListNat w, forceInt xv with
    | .val a', .val anti', .val wi', .val w', .val xv' => .val (a', anti', wi', w', xv')
    | _, _, _, _, _ => .dummy

theorem forceColInfo_eq (c : ColInfo) : forceColInfo c = .val c := by
  rcases c with ⟨a, anti, wi, w, xv⟩
  simp [forceColInfo, forceNat_eq, forceBool_eq, forceListNat_eq, forceInt_eq]

def lookupIdx (cacheT : BTree RawWord) (lutT : BTree ℕ) (w : RawWord) : Option ℕ :=
  let sw := fastSort w
  match forceNat (fastCode sw) with
  | .dummy => none
  | .val cd =>
    match forceNat (BTree.get lutT cd) with
    | .dummy => none
    | .val j =>
      if decide (j < 580 ∧ sw = BTree.get cacheT j) then some j else none

theorem lookupIdx_spec {lutT : BTree ℕ} {w : RawWord} {k : ℕ}
    (h : lookupIdx (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT w = some k) :
    k < 580 ∧ (index4 w).val = k := by
  unfold lookupIdx at h
  try dsimp only at h
  rw [forceNat_eq] at h
  try dsimp only at h
  rw [forceNat_eq] at h
  try dsimp only at h
  split_ifs at h with hc
  have hkeq : BTree.get lutT (fastCode (fastSort w)) = k := Option.some.inj h
  obtain ⟨hk, hsw⟩ := of_decide_eq_true hc
  rw [hkeq] at hk hsw
  rw [BTree.get_ofList [] 11 _ k (by omega), Array.getElem?_toList] at hsw
  exact ⟨hk, congrArg Fin.val (index4_eq_of_fastSort (k := ⟨k, hk⟩) hsw)⟩

def buildColInfos (cacheT : BTree RawWord) (lutT : BTree ℕ) (xVecT : BTree ℤ) :
    List Column → Option (List ColInfo)
  | [] => some []
  | c :: cs =>
    if decide (c.bin < 10) then
      match lookupIdx cacheT lutT c.w, buildColInfos cacheT lutT xVecT cs with
      | some wi, some rest =>
        if decide (c.w = BTree.get cacheT wi) then
          match forceColInfo (c.bin, c.anti, wi, c.w, BTree.get xVecT wi) with
          | .val inf => some (inf :: rest)
          | .dummy => none
        else none
      | _, _ => none
    else none

theorem buildColInfos_spec {lutT : BTree ℕ} :
    ∀ (cs : List Column) (infos : List ColInfo),
      buildColInfos (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT
        (BTree.ofList 0 11 xVec.toList) cs = some infos →
      infos.length = cs.length ∧
      ∀ (p : ℕ) (hp : p < cs.length),
        let c := cs[p]'hp
        let inf := (infos[p]?).getD colInfoDflt
        c.bin < 10 ∧ inf.1 = c.bin ∧ inf.2.1 = c.anti ∧
        inf.2.2.1 < 580 ∧ (Frontier580WordCache.cache[inf.2.2.1]?.getD [] = c.w) ∧
        inf.2.2.2.1 = c.w ∧ inf.2.2.2.2 = mon xField c.w := by
  intro cs
  induction cs with
  | nil =>
    intro infos h
    simp only [buildColInfos, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hp => by simp at hp⟩
  | cons c cs ih =>
    intro infos h
    unfold buildColInfos at h
    split_ifs at h with hbin
    cases h1 : lookupIdx (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT c.w <;>
      cases h2 : buildColInfos (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT
        (BTree.ofList 0 11 xVec.toList) cs
    · simp [h1, h2] at h
    · simp [h1, h2] at h
    · simp [h1, h2] at h
    · rename_i wi rest
      simp only [h1, h2] at h
      split_ifs at h with hcw
      rw [forceColInfo_eq] at h
      try dsimp only at h
      obtain rfl := Option.some.inj h
      have hbin' : c.bin < 10 := of_decide_eq_true hbin
      obtain ⟨hwi, _⟩ := lookupIdx_spec h1
      have hcw' : c.w = BTree.get (BTree.ofList [] 11 Frontier580WordCache.cache.toList) wi :=
        of_decide_eq_true hcw
      rw [BTree.get_ofList [] 11 _ wi (by omega), Array.getElem?_toList] at hcw'
      have hcw_idx : c.w = indexedWord4 ⟨wi, hwi⟩ := by
        rw [hcw', Frontier580WordCache.entry ⟨wi, hwi⟩]
      have hxv : BTree.get (BTree.ofList 0 11 xVec.toList) wi = mon xField c.w := by
        rw [BTree.get_ofList 0 11 _ wi (by omega), Array.getElem?_toList]
        simpa [item, hcw_idx] using xVec_eq ⟨wi, hwi⟩
      obtain ⟨hlen, hrest⟩ := ih rest h2
      refine ⟨by simp [hlen], fun p hp => ?_⟩
      cases p with
      | zero =>
        simp [List.getElem_cons_zero, hbin', hwi, hcw'.symm, hxv]
      | succ p' =>
        simpa only [List.getElem_cons_succ, List.getElem?_cons_succ] using hrest p' (by simpa using hp)

def scatterAt (idx : ℕ) (δ : ℤ) (t : BTree ℤ) : Option (BTree ℤ) :=
  if decide (idx < 580) then
    match strictAddInt 11 t idx δ with
    | .val t' => some t'
    | .dummy => none
  else none

def scatterWord (cacheT : BTree RawWord) (lutT : BTree ℕ) (w : RawWord) (δ : ℤ) (t : BTree ℤ) : Option (BTree ℤ) :=
  match lookupIdx cacheT lutT w with
  | some j =>
    match strictAddInt 11 t j δ with
    | .val t' => some t'
    | .dummy => none
  | none => none

theorem scatterAt_nat_spec {idx : ℕ} {δ : ℤ} {t t' : BTree ℤ}
    (hwf : BTree.WF 11 t) (hs : scatterAt idx δ t = some t') :
    BTree.WF 11 t' ∧ ∀ j : N4, BTree.get t' j.val = BTree.get t j.val + (if idx = j.val then δ else 0) := by
  unfold scatterAt at hs
  split_ifs at hs with hlt
  rw [strictAddInt_eq] at hs
  try dsimp only at hs
  obtain rfl := Option.some.inj hs
  have hlt' : idx < 580 := of_decide_eq_true hlt
  refine ⟨BTree.wf_addInt 11 t idx δ hwf, fun j => ?_⟩
  exact BTree.get_addInt 11 t idx δ j.val hwf (by omega) (by have := j.isLt; omega)

theorem scatterWord_spec {lutT : BTree ℕ} {w : RawWord} {δ : ℤ} {t t' : BTree ℤ}
    (hwf : BTree.WF 11 t)
    (hs : scatterWord (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT w δ t = some t') :
    BTree.WF 11 t' ∧ ∀ j : N4, BTree.get t' j.val = BTree.get t j.val + (if index4 w = j then δ else 0) := by
  unfold scatterWord at hs
  cases hl : lookupIdx (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT w with
  | none => simp [hl] at hs
  | some k =>
    rw [hl] at hs
    try dsimp only at hs
    rw [strictAddInt_eq] at hs
    try dsimp only at hs
    obtain rfl := Option.some.inj hs
    obtain ⟨hk, hkeq⟩ := lookupIdx_spec hl
    refine ⟨BTree.wf_addInt 11 t k δ hwf, fun j => ?_⟩
    rw [BTree.get_addInt 11 t k δ j.val hwf (by omega) (by have := j.isLt; omega)]
    have heq : (k = j.val) ↔ (index4 w = j) := by rw [← hkeq, Fin.ext_iff]
    simp only [heq]

theorem foldl_range_tree (n : ℕ) (step : ℕ → BTree ℤ → Option (BTree ℤ))
    (term : ℕ → N4 → ℤ)
    (hstep : ∀ k < n, ∀ t t', BTree.WF 11 t → step k t = some t' →
      BTree.WF 11 t' ∧ ∀ j : N4, BTree.get t' j.val = BTree.get t j.val + term k j) :
    ∀ (o : Option (BTree ℤ)) (tFinal : BTree ℤ),
      (List.range n).foldl (fun acc k => acc.bind (step k)) o = some tFinal →
      ∃ t0, o = some t0 ∧ (BTree.WF 11 t0 →
        BTree.WF 11 tFinal ∧
        ∀ j : N4, BTree.get tFinal j.val = BTree.get t0 j.val + ∑ k ∈ Finset.range n, term k j) := by
  induction n with
  | zero =>
    intro o tFinal h
    simp only [List.range_zero, List.foldl_nil] at h
    exact ⟨tFinal, h, fun hwf => ⟨hwf, fun _ => by simp⟩⟩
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
      refine ⟨hwfFin, fun j => ?_⟩
      rw [hgetFin j, hgetMid j, Finset.sum_range_succ, add_assoc]

theorem list_range_sum (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [← Finset.sum_range]
  induction n with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Finset.sum_range_succ, ih]

def buildHxRow (cols rank : ℕ) (infoT : BTree ColInfo) (uColT : BTree (List ℤ))
    (wantAnti : Bool) (a : ℕ) : List ℤ :=
  (List.range cols).foldl (fun acc p =>
    let inf := BTree.get infoT p
    if decide (inf.1 = a ∧ inf.2.1 = wantAnti) then
      match forceListInt (vecAddScaled inf.2.2.2.2 acc (BTree.get uColT p)) with
      | .val next => next
      | .dummy => acc
    else acc) (List.replicate rank 0)

theorem buildHxRow_spec (cols rank : ℕ) (infoT : BTree ColInfo) (uColT : BTree (List ℤ))
    (huLen : ∀ p < cols, (BTree.get uColT p).length = rank)
    (wantAnti : Bool) (a : ℕ) :
    (buildHxRow cols rank infoT uColT wantAnti a).length = rank ∧
    ∀ r < rank, ((buildHxRow cols rank infoT uColT wantAnti a)[r]?).getD 0 =
      ∑ p ∈ Finset.range cols,
        let inf := BTree.get infoT p
        if inf.1 = a ∧ inf.2.1 = wantAnti then ((BTree.get uColT p)[r]?).getD 0 * inf.2.2.2.2 else 0 := by
  unfold buildHxRow
  simp only [forceListInt_eq]
  have hgen : ∀ n ≤ cols,
      let v := (List.range n).foldl (fun acc p =>
        let inf := BTree.get infoT p
        if decide (inf.1 = a ∧ inf.2.1 = wantAnti) then
          vecAddScaled inf.2.2.2.2 acc (BTree.get uColT p)
        else acc) (List.replicate rank 0)
      v.length = rank ∧ ∀ r < rank, (v[r]?).getD 0 =
        ∑ p ∈ Finset.range n,
          let inf := BTree.get infoT p
          if inf.1 = a ∧ inf.2.1 = wantAnti then ((BTree.get uColT p)[r]?).getD 0 * inf.2.2.2.2 else 0 := by
    intro n hn
    induction n with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, List.length_replicate, Finset.range_zero, Finset.sum_empty]
      exact ⟨trivial, fun r hr => by simp [hr]⟩
    | succ m ih =>
      obtain ⟨hmLen, hmGet⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range m).foldl (fun acc p =>
        let inf := BTree.get infoT p
        if decide (inf.1 = a ∧ inf.2.1 = wantAnti) then
          vecAddScaled inf.2.2.2.2 acc (BTree.get uColT p)
        else acc) (List.replicate rank 0)
      have hum : (BTree.get uColT m).length = rank := huLen m (by omega)
      split_ifs with hc
      · have hc' := of_decide_eq_true hc
        refine ⟨by rw [vecAddScaled_length, hmLen], fun r hr => ?_⟩
        rw [vecAddScaled_getD _ prev _ (hmLen.trans hum.symm) r (hmLen ▸ hr), hmGet r hr, Finset.sum_range_succ]
        simp [hc']
      · have hc' : ¬((BTree.get infoT m).1 = a ∧ (BTree.get infoT m).2.1 = wantAnti) := by
          simpa using hc
        refine ⟨hmLen, fun r hr => ?_⟩
        rw [hmGet r hr, Finset.sum_range_succ]
        simp [hc']
  exact hgen cols le_rfl

def scatterHA (kxT tapT shaT : BTree (BTree ℤ)) : Option (BTree ℤ) :=
  let ha0 : ℤ := ((List.range 10).map (fun a =>
    let ka := BTree.get kxT a; let sa := BTree.get shaT a
    ((List.range 10).map (fun b => BTree.get ka b * BTree.get sa b)).sum)).sum
  let o0 := scatterAt 0 ha0 (BTree.zero 11)
  (List.range 20).foldl (fun acc c => acc.bind fun t =>
    let vc : ℤ := ((List.range 10).map (fun a =>
      let sa := BTree.get shaT a
      ((List.range (10 - a)).map (fun d => BTree.get (BTree.get tapT d) c * BTree.get sa (a + d))).sum)).sum
    scatterAt (c + 1) vc t) o0

def scatterHH (cols : ℕ) (cacheT : BTree RawWord) (lutT : BTree ℕ) (kxT tapT : BTree (BTree ℤ))
    (infoT : BTree ColInfo) (uColT hxT : BTree (List ℤ)) (o0 : Option (BTree ℤ)) : Option (BTree ℤ) :=
  (List.range cols).foldl (fun acc q => acc.bind fun t =>
    let inf := BTree.get infoT q
    if inf.2.1 then some t else
    let b := inf.1; let wq := inf.2.2.1; let w := inf.2.2.2.1
    let uCol := BTree.get uColT q
    match strictOfList forceInt 0 4 ((List.range 10).map (fun a => dotList (BTree.get hxT a) uCol)) with
    | .dummy => none
    | .val hqT =>
      let v0 : ℤ := ((List.range 10).map (fun a => BTree.get (BTree.get kxT a) b * BTree.get hqT a)).sum
      let o1 := scatterAt wq v0 t
      (List.range (min 20 (2 * (b + 1)))).foldl (fun acc2 c => acc2.bind fun t2 =>
        let vy : ℤ := ((List.range (b + 1)).map (fun a =>
          BTree.get (BTree.get tapT (b - a)) c * BTree.get hqT a)).sum
        scatterWord cacheT lutT (c :: w) vy t2) o1) o0

def scatterAA (cols : ℕ) (cacheT : BTree RawWord) (lutT : BTree ℕ) (kxT tapT : BTree (BTree ℤ))
    (infoT : BTree ColInfo) (uColT axT : BTree (List ℤ)) (o0 : Option (BTree ℤ)) : Option (BTree ℤ) :=
  (List.range cols).foldl (fun acc p => acc.bind fun t =>
    let inf := BTree.get infoT p
    if !inf.2.1 then some t else
    let a := inf.1; let wp := inf.2.2.1; let w := inf.2.2.2.1
    let uCol := BTree.get uColT p
    match strictOfList forceInt 0 4 ((List.range 10).map (fun b => dotList (BTree.get axT b) uCol)) with
    | .dummy => none
    | .val apT =>
      let ka := BTree.get kxT a
      let v0 : ℤ := ((List.range 10).map (fun b => BTree.get ka b * BTree.get apT b)).sum
      let o1 := scatterAt wp v0 t
      (List.range (min 20 (2 * (10 - a)))).foldl (fun acc2 c => acc2.bind fun t2 =>
        let vy : ℤ := ((List.range (10 - a)).map (fun d =>
          BTree.get (BTree.get tapT d) c * BTree.get apT (a + d))).sum
        scatterWord cacheT lutT (c :: w) vy t2) o1) o0

def scatterAH (cols : ℕ) (cacheT : BTree RawWord) (lutT : BTree ℕ) (kxT tapT : BTree (BTree ℤ))
    (infoT : BTree ColInfo) (uColT : BTree (List ℤ)) (o0 : Option (BTree ℤ)) : Option (BTree ℤ) :=
  (List.range cols).foldl (fun acc p => acc.bind fun t =>
    let infP := BTree.get infoT p
    if !infP.2.1 then some t else
    let ap := infP.1; let wp := infP.2.2.2.1; let uColP := BTree.get uColT p
    let kap := BTree.get kxT ap
    (List.range cols).foldl (fun accQ q => accQ.bind fun tQ =>
      let infQ := BTree.get infoT q
      if infQ.2.1 then some tQ else
      let aq := infQ.1; let wq := infQ.2.2.2.1
      match forceInt (dotList uColP (BTree.get uColT q)) with
      | .dummy => none
      | .val g =>
        if g == 0 then some tQ else
        let wBoth := wp ++ wq
        let o1 := scatterWord cacheT lutT wBoth (BTree.get kap aq * g) tQ
        if decide (ap ≤ aq) then
          let tapD := BTree.get tapT (aq - ap)
          (List.range (min 20 (2 * (aq - ap + 1)))).foldl (fun accC c => accC.bind fun tC =>
            let tc := BTree.get tapD c
            if tc == 0 then some tC else
            scatterWord cacheT lutT (c :: wBoth) (tc * g) tC) o1
        else o1) (some t)) o0

def checkLfDirect (m : ℕ) (B : Option ℕ) (u : Frontier580.Rows) (colArr : Array ℤ) : Bool :=
  match strictOfList forceListNat [] 11 Frontier580WordCache.cache.toList,
        strictBuildLutTree,
        strictOfList forceInt 0 11 xVec.toList with
  | .val cacheT, .val lutT, .val xVecT =>
    match buildColInfos cacheT lutT xVecT (lfCols B) with
    | none => false
    | some infos =>
      let cols := infos.length
      let uRows := u.toList.map Array.toList
      if !(decide (cols < 2048) && uRows.all (fun r => decide (r.length = cols))) then false else
      let rank := uRows.length
      match strictOfList forceColInfo colInfoDflt 11 infos,
            strictOfList forceListInt [] 11 (transposeL cols uRows),
            strictOfList forceBTreeInt (BTree.zero 4) 4 ((kxTab m).toList.map (fun r => BTree.ofList 0 4 r.toList)),
            strictOfList forceBTreeInt (BTree.zero 5) 4 (tapTab.toList.map (fun r => BTree.ofList 0 5 r.toList)) with
      | .val infoT, .val uColT, .val kxT, .val tapT =>
        match strictOfList forceListInt [] 4 ((List.range 10).map (buildHxRow cols rank infoT uColT false)),
              strictOfList forceListInt [] 4 ((List.range 10).map (buildHxRow cols rank infoT uColT true)) with
        | .val hxT, .val axT =>
          match strictOfList forceBTreeInt (BTree.zero 4) 4 ((List.range 10).map (fun a =>
            let ha := BTree.get hxT a
            BTree.ofList 0 4 ((List.range 10).map (fun b => dotList ha (BTree.get axT b))))) with
          | .val shaT =>
            let oHA := scatterHA kxT tapT shaT
            let oHH := scatterHH cols cacheT lutT kxT tapT infoT uColT hxT oHA
            let oAA := scatterAA cols cacheT lutT kxT tapT infoT uColT axT oHH
            match scatterAH cols cacheT lutT kxT tapT infoT uColT oAA with
            | none => false
            | some accFinal =>
              decide (((List.range 580).map (BTree.get accFinal)) = colArr.toList)
          | _ => false
        | _, _ => false
      | _, _, _, _ => false
  | _, _, _ => false

end FrontierPriceLF4
