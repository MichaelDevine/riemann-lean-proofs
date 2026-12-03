/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Cached radix vectors (xVec, xLet) on the 580 words, the VB4 packBank factorization theorem,
   and the zero-witness strict radix-tree kernel checker `frontier_cut4_block`.
   Degree-four port of `FrontierPriceCut`: left and right words of at most two letters, 580 words,
   trees of depth 11 for words and columns and depth 18 for the code lookup, radix 2^144. -/
import Frontier580Marks
import Frontier318Materialize
import Frontier318Linear
namespace FrontierPriceVB4
open Lean Elab Command Meta
open Frontier580 Frontier580Character Frontier580Structural FrontierWords BigOperators
open Frontier318 (RawWord Pair Term cutTerms)
open Frontier318Linear (row item scalar)
open Frontier318Materialize

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ### 1. Materialized and kernel-verified `xVec` (580) and `xLet` (20) -/

private def xVecRowsDef : FortyBoxArray.Rows := #[Frontier580WordCache.cache.map (fun w => B ^ mark4 w)]
private def xLetRowsDef : FortyBoxArray.Rows := #[(Array.range 20).map (fun c => B ^ (marks4[c]?.getD 0))]

frontier_trial xVecRows := xVecRowsDef
frontier_trial xLetRows := xLetRowsDef

def xVec : Array ℤ := row xVecRows 0
def xLet : Array ℤ := row xLetRows 0

private def checkXVecList : List ℤ → List RawWord → Bool
  | [], [] => true
  | x :: xs, w :: ws => decide (x = B ^ mark4 w) && checkXVecList xs ws
  | _, _ => false

private theorem checkXVecList_spec : ∀ (xs : List ℤ) (ws : List RawWord),
    checkXVecList xs ws = true →
    ∀ k < ws.length, (xs[k]?).getD 0 = B ^ mark4 ((ws[k]?).getD [])
  | [], [], _, k, hk => by simp at hk
  | _ :: _, [], h, _, _ => by simp [checkXVecList] at h
  | [], _ :: _, h, _, _ => by simp [checkXVecList] at h
  | x :: xs, w :: ws, h, 0, _ => by
    simp only [checkXVecList, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [h.1]
  | x :: xs, w :: ws, h, k + 1, hk => by
    simp only [checkXVecList, Bool.and_eq_true] at h
    simpa using checkXVecList_spec xs ws h.2 k (by simpa using hk)

private theorem xVecList_ok : checkXVecList xVec.toList Frontier580WordCache.cache.toList = true := by
  decide +kernel

private theorem xLetAll_ok : (List.range 20).all (fun c => decide (item xLet c = B ^ (marks4[c]?.getD 0))) = true := by
  decide +kernel

theorem xVec_eq (i : N4) : item xVec i.val = mon xField (indexedWord4 i) := by
  have hlen : Frontier580WordCache.cache.toList.length = 580 := by
    simp [Frontier580WordCache.linked, length_words4]
  have hi : i.val < Frontier580WordCache.cache.toList.length := by omega
  have h := checkXVecList_spec xVec.toList Frontier580WordCache.cache.toList xVecList_ok i.val hi
  simp only [Array.getElem?_toList] at h
  change (xVec[i.val]?).getD 0 = _
  rw [h, Frontier580WordCache.entry i, mon_xField]

theorem xLet_eq (c : ℕ) (hc : c < 20) : item xLet c = xField c :=
  of_decide_eq_true (List.all_eq_true.mp xLetAll_ok c (List.mem_range.mpr hc))

/-! ### 2. Cut column reindexing using cached word list -/

def cutL (s : ℕ) : List RawWord :=
  Frontier580WordCache.cache.toList.filter (fun w => decide (w.length ≤ 2 ∧ FrontierWords.cost w ≤ s))

def cutR (s : ℕ) : List RawWord :=
  Frontier580WordCache.cache.toList.filter (fun w => decide (w.length ≤ 2 ∧ FrontierWords.cost w ≤ 10 - s))

theorem cut4Columns_eq (s : ℕ) :
    cut4Columns s = (cutL s).flatMap (fun w => (cutR s).map (fun v => (w, v))) := by
  simp [cut4Columns, cutL, cutR, Frontier580WordCache.linked]

theorem flatMap_pair_length {α β : Type} (ls : List α) (rs : List β) :
    (ls.flatMap (fun w => rs.map (fun v => (w, v)))).length = ls.length * rs.length := by
  induction ls with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem flatMap_pair_getElem {α β : Type} (ls : List α) (rs : List β)
    (a : Fin ls.length) (b : Fin rs.length)
    (h : a.val * rs.length + b.val < (ls.flatMap (fun w => rs.map (fun v => (w, v)))).length) :
    (ls.flatMap (fun w => rs.map (fun v => (w, v))))[a.val * rs.length + b.val]'h =
      (ls[a.val], rs[b.val]) := by
  induction ls with
  | nil => exact Fin.elim0 a
  | cons x xs ih =>
    cases a using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, zero_mul, zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simp [b.isLt])]
      simp
    | succ a' =>
      simp only [Fin.val_succ, List.flatMap_cons, List.getElem_cons_succ]
      have hge : (rs.map (fun v => (x, v))).length ≤ (a'.val + 1) * rs.length + b.val := by
        simp only [List.length_map]; nlinarith
      rw [List.getElem_append_right hge]
      have hidx : (a'.val + 1) * rs.length + b.val - (rs.map (fun v => (x, v))).length =
          a'.val * rs.length + b.val := by
        simp only [List.length_map, Nat.add_mul, one_mul]; omega
      simp only [hidx]
      exact ih a' (by rw [flatMap_pair_length]; nlinarith [a'.isLt, b.isLt])

/-! ### 3. Strict binary radix trees (`CutTree`) and zero-witness direct cut checker -/

private inductive CutTree (α : Type) where
  | leaf (v : α)
  | node (l r : CutTree α)

private inductive StrictC (α : Type) where
  | val (x : α)
  | dummy

private def forceNatC : ℕ → StrictC ℕ
  | 0 => .val 0
  | .succ k => .val (.succ k)

private theorem forceNatC_eq (n : ℕ) : forceNatC n = .val n := by cases n <;> rfl

private def forceIntC : ℤ → StrictC ℤ
  | .ofNat n => match forceNatC n with | .val m => .val (.ofNat m) | .dummy => .dummy
  | .negSucc n => match forceNatC n with | .val m => .val (.negSucc m) | .dummy => .dummy

private theorem forceIntC_eq (x : ℤ) : forceIntC x = .val x := by
  cases x <;> simp [forceIntC, forceNatC_eq]

private def forceListNatC : List ℕ → StrictC (List ℕ)
  | [] => .val []
  | x :: xs =>
    match forceNatC x with
    | .val x' => match forceListNatC xs with | .val xs' => .val (x' :: xs') | .dummy => .dummy
    | .dummy => .dummy

private theorem forceListNatC_eq : ∀ l : List ℕ, forceListNatC l = .val l
  | [] => rfl
  | _ :: xs => by simp [forceListNatC, forceNatC_eq, forceListNatC_eq xs]

private def forceListIntC : List ℤ → StrictC (List ℤ)
  | [] => .val []
  | x :: xs =>
    match forceIntC x with
    | .val x' => match forceListIntC xs with | .val xs' => .val (x' :: xs') | .dummy => .dummy
    | .dummy => .dummy

private theorem forceListIntC_eq : ∀ l : List ℤ, forceListIntC l = .val l
  | [] => rfl
  | _ :: xs => by simp [forceListIntC, forceIntC_eq, forceListIntC_eq xs]

private def splitEO {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest => let p := splitEO rest; (x :: p.1, y :: p.2)

private def strictSplitEO {α : Type} : List α → StrictC (List α × List α)
  | [] => .val ([], [])
  | [x] => .val ([x], [])
  | x :: y :: rest =>
    match strictSplitEO rest with
    | .val (ev, od) => .val (x :: ev, y :: od)
    | .dummy => .dummy

private theorem strictSplitEO_eq {α : Type} : ∀ l : List α, strictSplitEO l = .val (splitEO l)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by simp [strictSplitEO, strictSplitEO_eq rest, splitEO]

private theorem splitEO_fst {α : Type} : ∀ (l : List α) (m : ℕ), (splitEO l).1[m]? = l[2 * m]?
  | [], _ => by simp [splitEO]
  | [_], 0 => by simp [splitEO]
  | [_], _ + 1 => by simp [splitEO]
  | _ :: _ :: _, 0 => by simp [splitEO]
  | _ :: _ :: rest, m + 1 => by
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2]; simpa [splitEO] using splitEO_fst rest m

private theorem splitEO_snd {α : Type} : ∀ (l : List α) (m : ℕ), (splitEO l).2[m]? = l[2 * m + 1]?
  | [], _ => by simp [splitEO]
  | [_], _ => by simp [splitEO]
  | _ :: _ :: _, 0 => by simp [splitEO]
  | _ :: _ :: rest, m + 1 => by
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h2]; simpa [splitEO] using splitEO_snd rest m

private def CutTree.ofList {α : Type} (dflt : α) : ℕ → List α → CutTree α
  | 0, l => .leaf (l.headD dflt)
  | d + 1, l => let p := splitEO l; .node (CutTree.ofList dflt d p.1) (CutTree.ofList dflt d p.2)

private def strictTreeOfList {α : Type} (fe : α → StrictC α) (dflt : α) : ℕ → List α → StrictC (CutTree α)
  | 0, l => match fe (l.headD dflt) with | .val v => .val (.leaf v) | .dummy => .dummy
  | d + 1, l =>
    match strictSplitEO l with
    | .val (ev, od) =>
      match strictTreeOfList fe dflt d ev with
      | .val tl => match strictTreeOfList fe dflt d od with | .val tr => .val (.node tl tr) | .dummy => .dummy
      | .dummy => .dummy
    | .dummy => .dummy

private theorem strictTreeOfList_eq {α : Type} (fe : α → StrictC α) (hfe : ∀ x, fe x = .val x) (dflt : α) :
    ∀ (d : ℕ) (l : List α), strictTreeOfList fe dflt d l = .val (CutTree.ofList dflt d l)
  | 0, _ => by simp [strictTreeOfList, CutTree.ofList, hfe]
  | d + 1, _ => by simp [strictTreeOfList, strictSplitEO_eq, strictTreeOfList_eq fe hfe dflt d, CutTree.ofList]

private def CutTree.get {α : Type} : CutTree α → ℕ → α
  | .leaf v, _ => v
  | .node l r, k => if k % 2 = 0 then CutTree.get l (k / 2) else CutTree.get r (k / 2)

private theorem CutTree.get_ofList {α : Type} (dflt : α) : ∀ (d : ℕ) (l : List α) (k : ℕ),
    k < 2 ^ d → CutTree.get (CutTree.ofList dflt d l) k = (l[k]?).getD dflt
  | 0, l, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0; cases l <;> simp [CutTree.ofList, CutTree.get, List.headD]
  | d + 1, l, k, hk => by
    have hdiv : k / 2 < 2 ^ d := by rw [Nat.pow_succ] at hk; omega
    simp only [CutTree.ofList, CutTree.get]
    split_ifs with hmod
    · rw [CutTree.get_ofList dflt d _ (k / 2) hdiv, splitEO_fst]; congr 2; omega
    · rw [CutTree.get_ofList dflt d _ (k / 2) hdiv, splitEO_snd]; congr 2; omega

private def CutTree.zero : ℕ → CutTree ℤ
  | 0 => .leaf 0
  | d + 1 => let z := CutTree.zero d; .node z z

private def strictZeroTree : ℕ → StrictC (CutTree ℤ)
  | 0 => .val (.leaf 0)
  | d + 1 => match strictZeroTree d with | .val z => .val (.node z z) | .dummy => .dummy

private theorem strictZeroTree_eq : ∀ d : ℕ, strictZeroTree d = .val (CutTree.zero d)
  | 0 => rfl
  | d + 1 => by simp [strictZeroTree, strictZeroTree_eq d, CutTree.zero]

private def CutTree.WF : ℕ → CutTree ℤ → Prop
  | 0, .leaf _ => True
  | 0, .node _ _ => False
  | _ + 1, .leaf _ => False
  | d + 1, .node l r => CutTree.WF d l ∧ CutTree.WF d r

private theorem CutTree.wf_zero : ∀ d : ℕ, CutTree.WF d (CutTree.zero d)
  | 0 => trivial
  | d + 1 => ⟨CutTree.wf_zero d, CutTree.wf_zero d⟩

private theorem CutTree.get_zero : ∀ (d k : ℕ), CutTree.get (CutTree.zero d) k = 0
  | 0, _ => rfl
  | d + 1, k => by simp only [CutTree.zero, CutTree.get]; split_ifs <;> exact CutTree.get_zero d (k / 2)

private def CutTree.addInt : ℕ → CutTree ℤ → ℕ → ℤ → CutTree ℤ
  | 0, .leaf v, _, δ => .leaf (v + δ)
  | d + 1, .node l r, k, δ =>
    if k % 2 = 0 then .node (CutTree.addInt d l (k / 2) δ) r
    else .node l (CutTree.addInt d r (k / 2) δ)
  | _, t, _, _ => t

private def strictAddTree : ℕ → CutTree ℤ → ℕ → ℤ → StrictC (CutTree ℤ)
  | 0, .leaf v, _, δ => match forceIntC (v + δ) with | .val s => .val (.leaf s) | .dummy => .dummy
  | d + 1, .node l r, k, δ =>
    if k % 2 = 0 then
      match strictAddTree d l (k / 2) δ with | .val tl => .val (.node tl r) | .dummy => .dummy
    else
      match strictAddTree d r (k / 2) δ with | .val tr => .val (.node l tr) | .dummy => .dummy
  | _, t, _, _ => .val t

private theorem strictAddTree_eq : ∀ (d : ℕ) (t : CutTree ℤ) (k : ℕ) (δ : ℤ),
    strictAddTree d t k δ = .val (CutTree.addInt d t k δ)
  | 0, .leaf _, _, _ => by simp [strictAddTree, CutTree.addInt, forceIntC_eq]
  | 0, .node _ _, _, _ => rfl
  | _ + 1, .leaf _, _, _ => rfl
  | d + 1, .node l r, k, δ => by
    simp only [strictAddTree, CutTree.addInt]; split_ifs <;> simp [strictAddTree_eq d]

private theorem CutTree.wf_addInt : ∀ (d : ℕ) (t : CutTree ℤ) (idx : ℕ) (δ : ℤ),
    CutTree.WF d t → CutTree.WF d (CutTree.addInt d t idx δ)
  | 0, .leaf _, _, _, _ => trivial
  | 0, .node _ _, _, _, h => False.elim h
  | _ + 1, .leaf _, _, _, h => False.elim h
  | d + 1, .node l r, idx, δ, ⟨hl, hr⟩ => by
    simp only [CutTree.addInt]; split_ifs
    · exact ⟨CutTree.wf_addInt d l (idx / 2) δ hl, hr⟩
    · exact ⟨hl, CutTree.wf_addInt d r (idx / 2) δ hr⟩

private theorem CutTree.get_addInt : ∀ (d : ℕ) (t : CutTree ℤ) (idx : ℕ) (δ : ℤ) (j : ℕ),
    CutTree.WF d t → idx < 2 ^ d → j < 2 ^ d →
    CutTree.get (CutTree.addInt d t idx δ) j = CutTree.get t j + (if idx = j then δ else 0)
  | 0, .leaf v, idx, δ, j, _, hidx, hj => by
    have hi0 : idx = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; simp [CutTree.addInt, CutTree.get]
  | 0, .node _ _, _, _, _, hwf, _, _ => False.elim hwf
  | _ + 1, .leaf _, _, _, _, hwf, _, _ => False.elim hwf
  | d + 1, .node l r, idx, δ, j, ⟨hwl, hwr⟩, hidx, hj => by
    have hid : idx / 2 < 2 ^ d := by rw [Nat.pow_succ] at hidx; omega
    have hjd : j / 2 < 2 ^ d := by rw [Nat.pow_succ] at hj; omega
    simp only [CutTree.addInt]
    by_cases hi : idx % 2 = 0 <;> by_cases hjm : j % 2 = 0
    · simp only [hi, ite_true, CutTree.get, hjm]
      rw [CutTree.get_addInt d l (idx / 2) δ (j / 2) hwl hid hjd]
      have heq : (idx / 2 = j / 2) ↔ (idx = j) := by omega
      simp only [heq]
    · have hne : idx ≠ j := by omega
      simp [hi, hjm, hne, CutTree.get]
    · have hne : idx ≠ j := by omega
      simp [hi, hjm, hne, CutTree.get]
    · simp only [hi, ite_false, CutTree.get, hjm]
      rw [CutTree.get_addInt d r (idx / 2) δ (j / 2) hwr hid hjd]
      have heq : (idx / 2 = j / 2) ↔ (idx = j) := by omega
      simp only [heq]

private def CutTree.zeroNat : ℕ → CutTree ℕ
  | 0 => .leaf 0
  | d + 1 => let z := CutTree.zeroNat d; .node z z

private def strictZeroNatC : ℕ → StrictC (CutTree ℕ)
  | 0 => .val (.leaf 0)
  | d + 1 => match strictZeroNatC d with | .val z => .val (.node z z) | .dummy => .dummy

private theorem strictZeroNatC_eq : ∀ d : ℕ, strictZeroNatC d = .val (CutTree.zeroNat d)
  | 0 => rfl
  | d + 1 => by simp [strictZeroNatC, strictZeroNatC_eq d, CutTree.zeroNat]

private def CutTree.setNat : ℕ → CutTree ℕ → ℕ → ℕ → CutTree ℕ
  | 0, .leaf _, _, v => .leaf v
  | d + 1, .node l r, k, v =>
    if k % 2 = 0 then .node (CutTree.setNat d l (k / 2) v) r
    else .node l (CutTree.setNat d r (k / 2) v)
  | _, t, _, _ => t

private def strictSetNatC : ℕ → CutTree ℕ → ℕ → ℕ → StrictC (CutTree ℕ)
  | 0, .leaf _, _, v => match forceNatC v with | .val v' => .val (.leaf v') | .dummy => .dummy
  | d + 1, .node l r, k, v =>
    if k % 2 = 0 then
      match strictSetNatC d l (k / 2) v with | .val tl => .val (.node tl r) | .dummy => .dummy
    else
      match strictSetNatC d r (k / 2) v with | .val tr => .val (.node l tr) | .dummy => .dummy
  | _, t, _, _ => .val t

private theorem strictSetNatC_eq : ∀ (d : ℕ) (t : CutTree ℕ) (k v : ℕ),
    strictSetNatC d t k v = .val (CutTree.setNat d t k v)
  | 0, .leaf _, _, _ => by simp [strictSetNatC, CutTree.setNat, forceNatC_eq]
  | 0, .node _ _, _, _ => rfl
  | _ + 1, .leaf _, _, _ => rfl
  | d + 1, .node l r, k, v => by
    simp only [strictSetNatC, CutTree.setNat]; split_ifs <;> simp [strictSetNatC_eq d]

private def buildCutLutAux : List RawWord → ℕ → CutTree ℕ → CutTree ℕ
  | [], _, t => t
  | w :: ws, i, t => buildCutLutAux ws (i + 1) (CutTree.setNat 18 t (fastCode w) i)

private def strictBuildCutLutAux : List RawWord → ℕ → CutTree ℕ → StrictC (CutTree ℕ)
  | [], _, t => .val t
  | w :: ws, i, t =>
    match forceNatC (fastCode w), forceNatC (i + 1) with
    | .val c, .val i' =>
      match strictSetNatC 18 t c i with
      | .val t' => strictBuildCutLutAux ws i' t'
      | .dummy => .dummy
    | _, _ => .dummy

private theorem strictBuildCutLutAux_eq : ∀ (ws : List RawWord) (i : ℕ) (t : CutTree ℕ),
    strictBuildCutLutAux ws i t = .val (buildCutLutAux ws i t)
  | [], _, _ => rfl
  | _ :: ws, _, _ => by simp [strictBuildCutLutAux, forceNatC_eq, strictSetNatC_eq, strictBuildCutLutAux_eq ws, buildCutLutAux]

private def buildCutLut : CutTree ℕ :=
  buildCutLutAux Frontier580WordCache.cache.toList 0 (CutTree.zeroNat 18)

private def strictBuildCutLut : StrictC (CutTree ℕ) :=
  match strictZeroNatC 18 with
  | .val z => strictBuildCutLutAux Frontier580WordCache.cache.toList 0 z
  | .dummy => .dummy

private theorem strictBuildCutLut_eq : strictBuildCutLut = .val buildCutLut := by
  simp [strictBuildCutLut, strictZeroNatC_eq, strictBuildCutLutAux_eq, buildCutLut]

private def cutLookupIdx (cacheT : CutTree RawWord) (lutT : CutTree ℕ) (w : RawWord) : Option ℕ :=
  let sw := fastSort w
  match forceNatC (fastCode sw) with
  | .dummy => none
  | .val cd =>
    match forceNatC (CutTree.get lutT cd) with
    | .dummy => none
    | .val j => if decide (j < 580 ∧ sw = CutTree.get cacheT j) then some j else none

private theorem cutLookupIdx_spec {lutT : CutTree ℕ} {w : RawWord} {k : ℕ}
    (h : cutLookupIdx (CutTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT w = some k) :
    k < 580 ∧ (index4 w).val = k := by
  unfold cutLookupIdx at h
  try dsimp only at h
  rw [forceNatC_eq] at h
  try dsimp only at h
  rw [forceNatC_eq] at h
  try dsimp only at h
  split_ifs at h with hc
  have hkeq : CutTree.get lutT (fastCode (fastSort w)) = k := Option.some.inj h
  obtain ⟨hk, hsw⟩ := of_decide_eq_true hc
  rw [hkeq] at hk hsw
  rw [CutTree.get_ofList [] 11 _ k (by omega), Array.getElem?_toList] at hsw
  exact ⟨hk, congrArg Fin.val (index4_eq_of_fastSort (k := ⟨k, hk⟩) hsw)⟩

private def cutScatterWord (cacheT : CutTree RawWord) (lutT : CutTree ℕ) (w : RawWord) (δ : ℤ) (t : CutTree ℤ) :
    Option (CutTree ℤ) :=
  match cutLookupIdx cacheT lutT w with
  | some j =>
    match strictAddTree 11 t j δ with
    | .val t' => some t'
    | .dummy => none
  | none => none

private theorem cutScatterWord_spec {lutT : CutTree ℕ} {w : RawWord} {δ : ℤ} {t t' : CutTree ℤ}
    (hwf : CutTree.WF 11 t)
    (hs : cutScatterWord (CutTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT w δ t = some t') :
    CutTree.WF 11 t' ∧ ∀ j : N4, CutTree.get t' j.val = CutTree.get t j.val + (if index4 w = j then δ else 0) := by
  unfold cutScatterWord at hs
  cases hl : cutLookupIdx (CutTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT w with
  | none => simp [hl] at hs
  | some k =>
    simp only [hl, strictAddTree_eq, Option.some.injEq] at hs
    subst hs
    obtain ⟨hk, hkeq⟩ := cutLookupIdx_spec hl
    refine ⟨CutTree.wf_addInt 11 t k δ hwf, fun j => ?_⟩
    rw [CutTree.get_addInt 11 t k δ j.val hwf (by omega) (by have := j.isLt; omega)]
    have heq : (k = j.val) ↔ (index4 w = j) := by rw [← hkeq, Fin.ext_iff]
    simp only [heq]

private def cutTransposeL (n : ℕ) : List (List ℤ) → List (List ℤ)
  | [] => List.replicate n []
  | r :: rs => List.zipWith List.cons r (cutTransposeL n rs)

private theorem cutTransposeL_length (n : ℕ) : ∀ rows : List (List ℤ), (∀ r ∈ rows, r.length = n) →
    (cutTransposeL n rows).length = n
  | [], _ => by simp [cutTransposeL]
  | r :: rs, h => by
    simp only [cutTransposeL, List.length_zipWith]
    rw [cutTransposeL_length n rs (fun x hx => h x (by simp [hx])), h r (by simp)]; simp

private theorem cutTransposeL_mem_length (n : ℕ) : ∀ (rows : List (List ℤ)),
    (∀ r ∈ rows, r.length = n) → ∀ c ∈ cutTransposeL n rows, c.length = rows.length
  | [], _, c, hc => by simp only [cutTransposeL, List.mem_replicate] at hc; rw [hc.2]; rfl
  | r :: rs, h, c, hc => by
    have hr : r.length = n := h r (by simp)
    have hrs : ∀ x ∈ rs, x.length = n := fun x hx => h x (by simp [hx])
    have hT : (cutTransposeL n rs).length = n := cutTransposeL_length n rs hrs
    simp only [cutTransposeL] at hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    have hk2 : k < (cutTransposeL n rs).length := by simp [List.length_zipWith, hr, hT] at hk; omega
    simp only [List.getElem_zipWith, List.length_cons]
    exact congrArg (· + 1) (cutTransposeL_mem_length n rs hrs _ (List.getElem_mem hk2))

private theorem cutTransposeL_getD (n : ℕ) : ∀ rows : List (List ℤ), (∀ r ∈ rows, r.length = n) →
    ∀ i j : ℕ, ((cutTransposeL n rows).getD j []).getD i 0 = (rows.getD i []).getD j 0
  | [], _, _, _ => by
    simp only [cutTransposeL, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> simp
  | r :: rs, h, i, j => by
    have hr : r.length = n := h r (by simp)
    have hrs : ∀ x ∈ rs, x.length = n := fun x hx => h x (by simp [hx])
    have hT : (cutTransposeL n rs).length = n := cutTransposeL_length n rs hrs
    have ih := cutTransposeL_getD n rs hrs
    simp only [cutTransposeL]
    by_cases hj : j < n
    · have hj1 : j < r.length := by omega
      have hj2 : j < (cutTransposeL n rs).length := by omega
      have hz : (List.zipWith List.cons r (cutTransposeL n rs))[j]? =
          some (r[j] :: (cutTransposeL n rs)[j]) := by
        simp [List.getElem?_zipWith, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2]
      simp only [List.getD_eq_getElem?_getD]
      rw [hz, Option.getD_some]
      cases i with
      | zero => simp [List.getElem?_eq_getElem hj1]
      | succ i =>
        have := ih i j
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some] at this
        simpa using this
    · have h1 : (List.zipWith List.cons r (cutTransposeL n rs)).getD j [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [List.length_zipWith, hr, hT]; omega)]; rfl
      rw [h1]
      have h2 : ((r :: rs).getD i []).getD j 0 = 0 := by
        have hrow : ((r :: rs).getD i []).length ≤ n := by
          cases hi : (r :: rs)[i]? with
          | none => simp [List.getD_eq_getElem?_getD, hi]
          | some x =>
            have hx : x ∈ r :: rs := List.mem_of_getElem? hi
            simp [List.getD_eq_getElem?_getD, hi, h x hx]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [h2]; simp

private def cutMulZero (x y : ℤ) : ℤ := if x == 0 || y == 0 then 0 else x * y

private theorem cutMulZero_eq (x y : ℤ) : cutMulZero x y = x * y := by
  unfold cutMulZero
  by_cases hx : (x == 0) = true
  · have hx0 : x = 0 := beq_iff_eq.mp hx; subst hx0; simp
  · by_cases hy : (y == 0) = true
    · have hy0 : y = 0 := beq_iff_eq.mp hy; subst hy0; simp
    · simp [hx, hy]

private def cutDotList : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => cutMulZero x y + cutDotList xs ys
  | _, _ => 0

private theorem cutDotList_eq_sum : ∀ (xs ys : List ℤ) (n : ℕ),
    xs.length = n → ys.length = n →
    cutDotList xs ys = ∑ r : Fin n, (xs[r.val]?.getD 0) * (ys[r.val]?.getD 0)
  | [], [], 0, _, _ => by simp [cutDotList]
  | _ :: xs, _ :: ys, n + 1, hx, hy => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy
    rw [cutDotList, cutMulZero_eq, cutDotList_eq_sum xs ys n hx hy, Fin.sum_univ_succ]; simp
  | [], _ :: _, 0, _, hy => by simp at hy
  | _ :: _, [], 0, hx, _ => by simp at hx
  | [], _, _ + 1, hx, _ => by simp at hx
  | _ :: _, [], _ + 1, _, hy => by simp at hy

private def cutVecAddScaled (s : ℤ) : List ℤ → List ℤ → List ℤ
  | a :: as, u :: us => (a + cutMulZero u s) :: cutVecAddScaled s as us
  | as, _ => as

private theorem cutVecAddScaled_length (s : ℤ) : ∀ (as us : List ℤ),
    (cutVecAddScaled s as us).length = as.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: as, _ :: us => congrArg (· + 1) (cutVecAddScaled_length s as us)

private theorem cutVecAddScaled_getD (s : ℤ) : ∀ (as us : List ℤ),
    as.length = us.length → ∀ r < as.length,
    ((cutVecAddScaled s as us)[r]?).getD 0 = (as[r]?).getD 0 + (us[r]?).getD 0 * s
  | [], _, _, r, hr => by simp at hr
  | _ :: _, [], h, _, _ => by simp at h
  | _ :: _, _ :: _, _, 0, _ => by simp [cutVecAddScaled, cutMulZero_eq]
  | _ :: as, _ :: us, h, r + 1, hr => by
    have h' : as.length = us.length := by simp at h; exact h
    have hr' : r < as.length := by simp at hr; omega
    simpa [cutVecAddScaled] using cutVecAddScaled_getD s as us h' r hr'

private def cutWeight1 : ℤ := 440894995591050

private theorem cutWeight1_eq : intWeight 1 = cutWeight1 := by
  rw [intWeight_one]; rfl

private def buildWordMons (cacheT : CutTree RawWord) (lutT : CutTree ℕ) (xVecT : CutTree ℤ) :
    List RawWord → Option (List ℤ)
  | [] => some []
  | w :: ws =>
    match cutLookupIdx cacheT lutT w, buildWordMons cacheT lutT xVecT ws with
    | some wi, some rest =>
      if decide (w = CutTree.get cacheT wi) then
        match forceIntC (CutTree.get xVecT wi) with
        | .val xv => some (xv :: rest)
        | .dummy => none
      else none
    | _, _ => none

private theorem buildWordMons_spec {lutT : CutTree ℕ} :
    ∀ (ws : List RawWord) (xs : List ℤ),
      buildWordMons (CutTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT
        (CutTree.ofList 0 11 xVec.toList) ws = some xs →
      xs.length = ws.length ∧
      ∀ (k : ℕ) (hk : k < ws.length), (xs[k]?).getD 0 = mon xField (ws[k]'hk) := by
  intro ws
  induction ws with
  | nil =>
    intro xs h; simp only [buildWordMons, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun _ hk => by simp at hk⟩
  | cons w ws ih =>
    intro xs h
    unfold buildWordMons at h
    cases h1 : cutLookupIdx (CutTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT w <;>
      cases h2 : buildWordMons (CutTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT
        (CutTree.ofList 0 11 xVec.toList) ws
    · simp [h1, h2] at h
    · simp [h1, h2] at h
    · simp [h1, h2] at h
    · rename_i wi rest
      simp only [h1, h2] at h
      split_ifs at h with hcw
      simp only [forceIntC_eq, Option.some.injEq] at h
      obtain rfl := h
      obtain ⟨hwi, _⟩ := cutLookupIdx_spec h1
      have hcw' : w = CutTree.get (CutTree.ofList [] 11 Frontier580WordCache.cache.toList) wi :=
        of_decide_eq_true hcw
      rw [CutTree.get_ofList [] 11 _ wi (by omega), Array.getElem?_toList] at hcw'
      have hcw_idx : w = indexedWord4 ⟨wi, hwi⟩ := by rw [hcw', Frontier580WordCache.entry ⟨wi, hwi⟩]
      have hxv : CutTree.get (CutTree.ofList 0 11 xVec.toList) wi = mon xField w := by
        rw [CutTree.get_ofList 0 11 _ wi (by omega), Array.getElem?_toList]
        simpa [item, hcw_idx] using xVec_eq ⟨wi, hwi⟩
      obtain ⟨hlen, hrest⟩ := ih rest h2
      refine ⟨by simp [hlen], fun k hk => ?_⟩
      cases k with
      | zero => simp [hxv]
      | succ k' => simpa using hrest k' (by simpa using hk)

private def buildCutVec (cnt rank : ℕ) (idxFn : ℕ → ℕ) (xT : CutTree ℤ) (uColT : CutTree (List ℤ)) : List ℤ :=
  (List.range cnt).foldl (fun acc k =>
    match forceListIntC (cutVecAddScaled (CutTree.get xT k) acc (CutTree.get uColT (idxFn k))) with
    | .val next => next
    | .dummy => acc) (List.replicate rank 0)

private theorem buildCutVec_spec (cnt rank : ℕ) (idxFn : ℕ → ℕ) (xT : CutTree ℤ) (uColT : CutTree (List ℤ))
    (huLen : ∀ k < cnt, (CutTree.get uColT (idxFn k)).length = rank) :
    (buildCutVec cnt rank idxFn xT uColT).length = rank ∧
    ∀ r < rank, ((buildCutVec cnt rank idxFn xT uColT)[r]?).getD 0 =
      ∑ k ∈ Finset.range cnt, ((CutTree.get uColT (idxFn k))[r]?).getD 0 * CutTree.get xT k := by
  unfold buildCutVec
  simp only [forceListIntC_eq]
  have hgen : ∀ n ≤ cnt,
      let v := (List.range n).foldl (fun acc k =>
        cutVecAddScaled (CutTree.get xT k) acc (CutTree.get uColT (idxFn k))) (List.replicate rank 0)
      v.length = rank ∧ ∀ r < rank, (v[r]?).getD 0 =
        ∑ k ∈ Finset.range n, ((CutTree.get uColT (idxFn k))[r]?).getD 0 * CutTree.get xT k := by
    intro n hn
    induction n with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, List.length_replicate, Finset.range_zero, Finset.sum_empty]
      exact ⟨trivial, fun r hr => by simp [hr]⟩
    | succ m ih =>
      obtain ⟨hmLen, hmGet⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range m).foldl (fun acc k =>
        cutVecAddScaled (CutTree.get xT k) acc (CutTree.get uColT (idxFn k))) (List.replicate rank 0)
      have hum : (CutTree.get uColT (idxFn m)).length = rank := huLen m (by omega)
      refine ⟨by rw [cutVecAddScaled_length, hmLen], fun r hr => ?_⟩
      rw [cutVecAddScaled_getD _ prev _ (hmLen.trans hum.symm) r (hmLen ▸ hr), hmGet r hr, Finset.sum_range_succ]
  exact hgen cnt le_rfl

private theorem cutFold_range (n : ℕ) (step : ℕ → CutTree ℤ → Option (CutTree ℤ))
    (term : ℕ → N4 → ℤ)
    (hstep : ∀ k < n, ∀ t t', CutTree.WF 11 t → step k t = some t' →
      CutTree.WF 11 t' ∧ ∀ j : N4, CutTree.get t' j.val = CutTree.get t j.val + term k j) :
    ∀ (o : Option (CutTree ℤ)) (tFinal : CutTree ℤ),
      (List.range n).foldl (fun acc k => acc.bind (step k)) o = some tFinal →
      ∃ t0, o = some t0 ∧ (CutTree.WF 11 t0 →
        CutTree.WF 11 tFinal ∧
        ∀ j : N4, CutTree.get tFinal j.val = CutTree.get t0 j.val + ∑ k ∈ Finset.range n, term k j) := by
  induction n with
  | zero =>
    intro o tFinal h; simp only [List.range_zero, List.foldl_nil] at h
    exact ⟨tFinal, h, fun hwf => ⟨hwf, fun _ => by simp⟩⟩
  | succ m ih =>
    intro o tFinal h
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    cases hm : (List.range m).foldl (fun acc k => acc.bind (step k)) o with
    | none => rw [hm] at h; simp at h
    | some tMid =>
      rw [hm, Option.bind_some] at h
      obtain ⟨t0, ho, hprev⟩ := ih (fun k hk => hstep k (by omega)) o tMid hm
      refine ⟨t0, ho, fun hwf0 => ?_⟩
      obtain ⟨hwfMid, hgetMid⟩ := hprev hwf0
      obtain ⟨hwfFin, hgetFin⟩ := hstep m (by omega) tMid tFinal hwfMid h
      exact ⟨hwfFin, fun j => by rw [hgetFin j, hgetMid j, Finset.sum_range_succ, add_assoc]⟩

def checkCutDirect (s : ℕ) (u : Frontier580.Rows) (colArr : Array ℤ) : Bool :=
  match strictTreeOfList forceListNatC [] 11 Frontier580WordCache.cache.toList,
        strictBuildCutLut,
        strictTreeOfList forceIntC 0 11 xVec.toList with
  | .val cacheT, .val lutT, .val xVecT =>
    let ls := cutL s
    let rs := cutR s
    let nL := ls.length
    let nR := rs.length
    let cols := nL * nR
    let uRows := u.toList.map Array.toList
    if !(decide (nL < 2048 ∧ nR < 2048 ∧ cols < 2048) && uRows.all (fun r => decide (r.length = cols))) then false else
    match buildWordMons cacheT lutT xVecT ls, buildWordMons cacheT lutT xVecT rs with
    | some lMons, some rMons =>
      let rank := uRows.length
      match strictTreeOfList forceListNatC [] 11 ls,
            strictTreeOfList forceListNatC [] 11 rs,
            strictTreeOfList forceIntC 0 11 lMons,
            strictTreeOfList forceIntC 0 11 rMons,
            strictTreeOfList forceListIntC [] 11 (cutTransposeL cols uRows),
            strictZeroTree 11 with
      | .val lWT, .val rWT, .val lXT, .val rXT, .val uColT, .val zeroT =>
        match strictTreeOfList forceListIntC [] 11
                ((List.range nR).map (fun b => buildCutVec nL rank (fun a => a * nR + b) lXT uColT)),
              strictTreeOfList forceListIntC [] 11
                ((List.range nL).map (fun a => buildCutVec nR rank (fun b => a * nR + b) rXT uColT)) with
        | .val fT, .val gT =>
          let oFinal := (List.range cols).foldl (fun acc p => acc.bind fun t =>
            let b1 := p / nR
            let a2 := p % nR
            match forceIntC (cutDotList (CutTree.get gT b1) (CutTree.get fT a2)) with
            | .dummy => none
            | .val h =>
              if h == 0 then some t else
              cutScatterWord cacheT lutT (CutTree.get lWT b1 ++ CutTree.get rWT a2) (cutWeight1 * h) t) (some zeroT)
          match oFinal with
          | none => false
          | some accFinal => decide (((List.range 580).map (CutTree.get accFinal)) = colArr.toList)
        | _, _ => false
      | _, _, _, _, _, _ => false
    | _, _ => false
  | _, _, _ => false

theorem cut_direct_sound (s : ℕ) (hs : s ≤ 10) (u : Frontier580.Rows)
    (colArr : Array ℤ) (hOk : checkCutDirect s u colArr = true)
    (m : ℕ) (v : IntBank4) (j : N4) :
    packBank4 xField (iscatter4 m v ⟨.cut4 s, u⟩) j = packBank4 xField v j + item colArr j.val := by
  unfold checkCutDirect at hOk
  rw [strictTreeOfList_eq forceListNatC forceListNatC_eq,
      strictBuildCutLut_eq,
      strictTreeOfList_eq forceIntC forceIntC_eq] at hOk
  try dsimp only at hOk
  set cacheT := CutTree.ofList [] 11 Frontier580WordCache.cache.toList
  generalize buildCutLut = lutT at hOk
  set xVecT := CutTree.ofList 0 11 xVec.toList
  set ls := cutL s
  set rs := cutR s
  set nL := ls.length
  set nR := rs.length
  set cols := nL * nR
  set uRows := u.toList.map Array.toList
  by_cases hRect : (decide (nL < 2048 ∧ nR < 2048 ∧ cols < 2048) && uRows.all (fun r => decide (r.length = cols))) = true
  · rw [hRect] at hOk
    try dsimp only at hOk
    rw [if_neg (by decide)] at hOk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hRect
    obtain ⟨⟨hnLcap, hnRcap, hColsCap⟩, hRowLen⟩ := hRect
    cases hLM : buildWordMons cacheT lutT xVecT ls <;> cases hRM : buildWordMons cacheT lutT xVecT rs
    · rw [hLM, hRM] at hOk; cases hOk
    · rw [hLM, hRM] at hOk; cases hOk
    · rw [hLM, hRM] at hOk; cases hOk
    · rename_i lMons rMons
      rw [hLM, hRM] at hOk
      try dsimp only at hOk
      rw [strictTreeOfList_eq forceListNatC forceListNatC_eq,
          strictTreeOfList_eq forceListNatC forceListNatC_eq,
          strictTreeOfList_eq forceIntC forceIntC_eq,
          strictTreeOfList_eq forceIntC forceIntC_eq,
          strictTreeOfList_eq forceListIntC forceListIntC_eq,
          strictZeroTree_eq] at hOk
      try dsimp only at hOk
      rw [strictTreeOfList_eq forceListIntC forceListIntC_eq,
          strictTreeOfList_eq forceListIntC forceListIntC_eq] at hOk
      try dsimp only at hOk
      simp only [forceIntC_eq] at hOk
      try dsimp only at hOk
      obtain ⟨hLMlen, hLMget⟩ := buildWordMons_spec ls lMons hLM
      obtain ⟨hRMlen, hRMget⟩ := buildWordMons_spec rs rMons hRM
      set rank := uRows.length
      have hRankEq : rank = u.size := by simp [rank, uRows]
      set lWT := CutTree.ofList [] 11 ls
      set rWT := CutTree.ofList [] 11 rs
      set lXT := CutTree.ofList 0 11 lMons
      set rXT := CutTree.ofList 0 11 rMons
      set uColT := CutTree.ofList [] 11 (cutTransposeL cols uRows)
      set fT := CutTree.ofList [] 11 ((List.range nR).map (fun b => buildCutVec nL rank (fun a => a * nR + b) lXT uColT))
      set gT := CutTree.ofList [] 11 ((List.range nL).map (fun a => buildCutVec nR rank (fun b => a * nR + b) rXT uColT))
      generalize hFold : (List.range cols).foldl (fun acc p => acc.bind fun t =>
          if cutDotList (CutTree.get gT (p / nR)) (CutTree.get fT (p % nR)) == 0 then some t else
          cutScatterWord cacheT lutT (CutTree.get lWT (p / nR) ++ CutTree.get rWT (p % nR))
            (cutWeight1 * cutDotList (CutTree.get gT (p / nR)) (CutTree.get fT (p % nR))) t)
          (some (CutTree.zero 11)) = oRes at hOk
      cases oRes with
      | none => cases hOk
      | some accFinal =>
        simp only [decide_eq_true_eq] at hOk
        have hColItem : item colArr j.val = CutTree.get accFinal j.val := by
          have hget := congrArg (fun l : List ℤ => (l[j.val]?).getD 0) hOk
          simp only [List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
            Array.getElem?_toList] at hget
          exact hget.symm
        rw [hColItem]
        have hTlen : (cutTransposeL cols uRows).length = cols := cutTransposeL_length cols uRows hRowLen
        have huColLen (p : ℕ) (hp : p < cols) : (CutTree.get uColT p).length = rank := by
          have hpT : p < (cutTransposeL cols uRows).length := by omega
          rw [CutTree.get_ofList [] 11 _ p (by omega), List.getElem?_eq_getElem hpT, Option.getD_some]
          exact cutTransposeL_mem_length cols uRows hRowLen _ (List.getElem_mem hpT)
        have huColGet (p : ℕ) (hp : p < cols) (r : Fin rank) :
            ((CutTree.get uColT p)[r.val]?).getD 0 = coord u r.val p := by
          have hpT : p < (cutTransposeL cols uRows).length := by omega
          rw [CutTree.get_ofList [] 11 _ p (by omega), List.getElem?_eq_getElem hpT, Option.getD_some]
          have htd := cutTransposeL_getD cols uRows hRowLen r.val p
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpT, Option.getD_some] at htd
          rw [htd]
          have hr' : r.val < u.toList.length := by simpa [rank, uRows] using r.isLt
          have hrSz : r.val < u.size := by omega
          simp [uRows, List.getElem?_map, List.getElem?_eq_getElem hr', Array.getElem?_eq_getElem hrSz, coord, Array.getElem?_toList]
        have hlXGet (a : Fin nL) : CutTree.get lXT a.val = mon xField (ls[a.val]'a.isLt) := by
          rw [CutTree.get_ofList 0 11 _ a.val (by omega)]
          exact hLMget a.val a.isLt
        have hrXGet (b : Fin nR) : CutTree.get rXT b.val = mon xField (rs[b.val]'b.isLt) := by
          rw [CutTree.get_ofList 0 11 _ b.val (by omega)]
          exact hRMget b.val b.isLt
        have hlWGet (a : Fin nL) : CutTree.get lWT a.val = ls[a.val]'a.isLt := by
          rw [CutTree.get_ofList [] 11 _ a.val (by omega), List.getElem?_eq_getElem a.isLt, Option.getD_some]
        have hrWGet (b : Fin nR) : CutTree.get rWT b.val = rs[b.val]'b.isLt := by
          rw [CutTree.get_ofList [] 11 _ b.val (by omega), List.getElem?_eq_getElem b.isLt, Option.getD_some]
        have hfSpec (b : Fin nR) :
            (CutTree.get fT b.val).length = rank ∧
            ∀ r : Fin rank, ((CutTree.get fT b.val)[r.val]?).getD 0 =
              ∑ a : Fin nL, coord u r.val (a.val * nR + b.val) * mon xField (ls[a.val]'a.isLt) := by
          rw [CutTree.get_ofList [] 11 _ b.val (by omega), List.getElem?_map, List.getElem?_range b.isLt,
            Option.map_some, Option.getD_some]
          obtain ⟨hl, hg⟩ := buildCutVec_spec nL rank (fun a => a * nR + b.val) lXT uColT
            (fun a ha => huColLen (a * nR + b.val) (by change a * nR + b.val < nL * nR; nlinarith [b.isLt]))
          refine ⟨hl, fun r => ?_⟩
          rw [hg r.val r.isLt, Finset.sum_range]
          apply Finset.sum_congr rfl; intro a _
          rw [huColGet (a.val * nR + b.val) (by change a.val * nR + b.val < nL * nR; nlinarith [a.isLt, b.isLt]) r, hlXGet a]
        have hgSpec (a : Fin nL) :
            (CutTree.get gT a.val).length = rank ∧
            ∀ r : Fin rank, ((CutTree.get gT a.val)[r.val]?).getD 0 =
              ∑ b : Fin nR, coord u r.val (a.val * nR + b.val) * mon xField (rs[b.val]'b.isLt) := by
          rw [CutTree.get_ofList [] 11 _ a.val (by omega), List.getElem?_map, List.getElem?_range a.isLt,
            Option.map_some, Option.getD_some]
          obtain ⟨hl, hg⟩ := buildCutVec_spec nR rank (fun b => a.val * nR + b) rXT uColT
            (fun b hb => huColLen (a.val * nR + b) (by change a.val * nR + b < nL * nR; nlinarith [a.isLt]))
          refine ⟨hl, fun r => ?_⟩
          rw [hg r.val r.isLt, Finset.sum_range]
          apply Finset.sum_congr rfl; intro b _
          rw [huColGet (a.val * nR + b.val) (by change a.val * nR + b.val < nL * nR; nlinarith [a.isLt, b.isLt]) r, hrXGet b]
        obtain ⟨t0, ho0, hStep⟩ := cutFold_range cols
          (fun p t =>
            if cutDotList (CutTree.get gT (p / nR)) (CutTree.get fT (p % nR)) == 0 then some t else
            cutScatterWord cacheT lutT (CutTree.get lWT (p / nR) ++ CutTree.get rWT (p % nR))
              (cutWeight1 * cutDotList (CutTree.get gT (p / nR)) (CutTree.get fT (p % nR))) t)
          (fun p jj =>
            let b1 := p / nR; let a2 := p % nR
            let h := cutDotList (CutTree.get gT b1) (CutTree.get fT a2)
            if index4 (CutTree.get lWT b1 ++ CutTree.get rWT a2) = jj then cutWeight1 * h else 0)
          (fun p _ t t' hwf hst => by
            try dsimp only at hst ⊢
            set h := cutDotList (CutTree.get gT (p / nR)) (CutTree.get fT (p % nR))
            by_cases hh0 : (h == 0) = true
            · have hh : h = 0 := beq_iff_eq.mp hh0
              simp only [hh0, ite_true, Option.some.injEq] at hst
              subst hst
              exact ⟨hwf, fun _ => by simp [hh]⟩
            · simp only [hh0, Bool.false_eq_true, ite_false] at hst
              exact cutScatterWord_spec hwf hst)
          (some (CutTree.zero 11)) accFinal hFold
        obtain rfl := Option.some.inj ho0
        obtain ⟨_, hGetAcc⟩ := hStep (CutTree.wf_zero 11)
        rw [hGetAcc j, CutTree.get_zero, zero_add, Finset.sum_range]
        simp only [iscatter4]
        rw [packBank4_iexpand (cut4Columns s) u cutTerms (fun _ ha _ hb _ ht => cut4_permitted hs ha hb ht) v xField j]
        apply congrArg (packBank4 xField v j + ·)
        have hcsLen : (cut4Columns s).length = nL * nR := by rw [cut4Columns_eq, flatMap_pair_length]
        let eLen : Fin (nL * nR) ≃ Fin (cut4Columns s).length := finCongr hcsLen.symm
        rw [← Equiv.sum_comp eLen]
        simp_rw [← Equiv.sum_comp eLen]
        let eProd : Fin nL × Fin nR ≃ Fin (nL * nR) := finProdFinEquiv
        rw [← Equiv.sum_comp eProd]
        simp_rw [← Equiv.sum_comp eProd]
        have hcsGet (a : Fin nL) (b : Fin nR) (hp : a.val * nR + b.val < (cut4Columns s).length) :
            (cut4Columns s)[a.val * nR + b.val]'hp = (ls[a.val]'a.isLt, rs[b.val]'b.isLt) := by
          have hp' : a.val * rs.length + b.val < (ls.flatMap (fun w => rs.map (fun v => (w, v)))).length := by
            rw [← cut4Columns_eq]; exact hp
          simpa [cut4Columns_eq] using flatMap_pair_getElem ls rs a b hp'
        have hgrEq (c1 c2 : Fin (cut4Columns s).length) :
            intGram u c1.val c2.val = ∑ r : Fin rank, coord u r.val c1.val * coord u r.val c2.val := by
          rw [gram_int, ← Fin.sum_congr' _ hRankEq.symm]; rfl
        have hterm (p q : Fin nL × Fin nR) :
            intGram u (eLen (eProd p)).val (eLen (eProd q)).val *
              ((cutTerms ((cut4Columns s).get (eLen (eProd p))) ((cut4Columns s).get (eLen (eProd q)))).map
                (fun t => if index4 t.2.2 = j then intWeight t.1 * mon xField t.2.1 else 0)).sum =
            cutWeight1 * (if index4 (ls[q.1.val]'q.1.isLt ++ rs[p.2.val]'p.2.isLt) = j then
              ∑ r : Fin rank,
                (coord u r.val (p.1.val * nR + p.2.val) * mon xField (ls[p.1.val]'p.1.isLt)) *
                (coord u r.val (q.1.val * nR + q.2.val) * mon xField (rs[q.2.val]'q.2.isLt))
              else 0) := by
          have hpv : (eLen (eProd p)).val = p.1.val * nR + p.2.val := by
            simp [eLen, eProd, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
          have hqv : (eLen (eProd q)).val = q.1.val * nR + q.2.val := by
            simp [eLen, eProd, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
          have hgp : (cut4Columns s).get (eLen (eProd p)) = (ls[p.1.val]'p.1.isLt, rs[p.2.val]'p.2.isLt) := by
            simpa [List.get_eq_getElem, hpv] using hcsGet p.1 p.2 (hpv ▸ (eLen (eProd p)).isLt)
          have hgq : (cut4Columns s).get (eLen (eProd q)) = (ls[q.1.val]'q.1.isLt, rs[q.2.val]'q.2.isLt) := by
            simpa [List.get_eq_getElem, hqv] using hcsGet q.1 q.2 (hqv ▸ (eLen (eProd q)).isLt)
          rw [hgp, hgq, hgrEq]
          simp only [cutTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            hpv, hqv, mon_append, cutWeight1_eq]
          split_ifs
          · rw [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
          · ring
        simp_rw [hterm, ← Finset.mul_sum]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        have hcol4 :
            (∑ a1 : Fin nL, ∑ a2 : Fin nR, ∑ b1 : Fin nL, ∑ b2 : Fin nR,
              if index4 (ls[b1.val]'b1.isLt ++ rs[a2.val]'a2.isLt) = j then
                ∑ r : Fin rank,
                  (coord u r.val (a1.val * nR + a2.val) * mon xField (ls[a1.val]'a1.isLt)) *
                  (coord u r.val (b1.val * nR + b2.val) * mon xField (rs[b2.val]'b2.isLt))
              else 0) =
            ∑ b1 : Fin nL, ∑ a2 : Fin nR,
              if index4 (ls[b1.val]'b1.isLt ++ rs[a2.val]'a2.isLt) = j then
                cutDotList (CutTree.get gT b1.val) (CutTree.get fT a2.val)
              else 0 := by
          trans (∑ b1 : Fin nL, ∑ a2 : Fin nR, ∑ a1 : Fin nL, ∑ b2 : Fin nR,
              if index4 (ls[b1.val]'b1.isLt ++ rs[a2.val]'a2.isLt) = j then
                ∑ r : Fin rank,
                  (coord u r.val (a1.val * nR + a2.val) * mon xField (ls[a1.val]'a1.isLt)) *
                  (coord u r.val (b1.val * nR + b2.val) * mon xField (rs[b2.val]'b2.isLt))
              else 0)
          · rw [Finset.sum_comm]
            simp_rw [show ∀ a2 : Fin nR, (∑ a1 : Fin nL, ∑ b1 : Fin nL, ∑ b2 : Fin nR,
                if index4 (ls[b1.val]'b1.isLt ++ rs[a2.val]'a2.isLt) = j then
                  ∑ r : Fin rank,
                    (coord u r.val (a1.val * nR + a2.val) * mon xField (ls[a1.val]'a1.isLt)) *
                    (coord u r.val (b1.val * nR + b2.val) * mon xField (rs[b2.val]'b2.isLt))
                else 0) = (∑ b1 : Fin nL, ∑ a1 : Fin nL, ∑ b2 : Fin nR,
                if index4 (ls[b1.val]'b1.isLt ++ rs[a2.val]'a2.isLt) = j then
                  ∑ r : Fin rank,
                    (coord u r.val (a1.val * nR + a2.val) * mon xField (ls[a1.val]'a1.isLt)) *
                    (coord u r.val (b1.val * nR + b2.val) * mon xField (rs[b2.val]'b2.isLt))
                else 0) from fun _ => Finset.sum_comm]
            rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b1 _
          apply Finset.sum_congr rfl; intro a2 _
          split_ifs
          · rw [cutDotList_eq_sum _ _ rank (hgSpec b1).1 (hfSpec a2).1]
            simp_rw [(hgSpec b1).2, (hfSpec a2).2]
            calc
              (∑ a1 : Fin nL, ∑ b2 : Fin nR, ∑ r : Fin rank,
                  (coord u r.val (a1.val * nR + a2.val) * mon xField (ls[a1.val]'a1.isLt)) *
                  (coord u r.val (b1.val * nR + b2.val) * mon xField (rs[b2.val]'b2.isLt)))
                = ∑ a1 : Fin nL, ∑ r : Fin rank, ∑ b2 : Fin nR, _ := by
                    apply Finset.sum_congr rfl; intro a1 _; exact Finset.sum_comm
              _ = ∑ r : Fin rank, ∑ a1 : Fin nL, ∑ b2 : Fin nR, _ := Finset.sum_comm
              _ = _ := by
                    apply Finset.sum_congr rfl; intro r _
                    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                    apply Finset.sum_congr rfl; intro a1 _; apply Finset.sum_congr rfl; intro b2 _; ring
          · simp
        rw [hcol4]
        symm
        rw [← Equiv.sum_comp eProd, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b1 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a2 _
        have hp_eq : eProd (b1, a2) = ⟨b1.val * nR + a2.val, by nlinarith [b1.isLt, a2.isLt]⟩ := by
          ext; simp [eProd, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
        have hdiv : (eProd (b1, a2)).val / nR = b1.val := by
          rw [hp_eq]; try dsimp only
          have hnR0 : 0 < nR := Nat.pos_of_ne_zero (by have := a2.isLt; omega)
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnR0, Nat.div_eq_of_lt a2.isLt, zero_add]
        have hmod : (eProd (b1, a2)).val % nR = a2.val := by
          rw [hp_eq]; try dsimp only
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a2.isLt]
        try dsimp only
        rw [hdiv, hmod, hlWGet b1, hrWGet a2]
        split_ifs <;> ring
  · have hRectF : (decide (nL < 2048 ∧ nR < 2048 ∧ cols < 2048) && uRows.all (fun r => decide (r.length = cols))) = false :=
      Bool.eq_false_iff.mpr hRect
    rw [hRectF] at hOk
    simp only [Bool.not_false, ite_true] at hOk
    cases hOk

/-! ### 4. Meta-elaborator `frontier_cut4_block` (zero intermediate witnesses) -/

private def mkSigned (v : Int) : Expr := match v with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkNatLit n)

elab "frontier_cut4_block " id:ident sNum:num uId:ident : command => do
  let s := sNum.getNat
  if s > 10 then throwError "cut4 s > 10"
  let (uExpr, uVal) ← liftTermElabM do
    let e ← Term.elabTerm uId (some (mkConst ``Frontier580.Rows))
    let v ← unsafe evalExpr Frontier580.Rows (← inferType e) e
    return (e, v)
  let ns := (← getCurrNamespace) ++ id.getId
  let cache := Frontier580WordCache.cache
  let xv := xVec
  let mut lIdx : Array Nat := #[]
  let mut rIdx : Array Nat := #[]
  for i in [:580] do
    let w := cache[i]!
    if w.length ≤ 2 ∧ FrontierWords.cost w ≤ s then lIdx := lIdx.push i
    if w.length ≤ 2 ∧ FrontierWords.cost w ≤ 10 - s then rIdx := rIdx.push i
  let nL := lIdx.size
  let nR := rIdx.size
  let rank := uVal.size
  let fTabT : FortyBoxArray.Rows := Array.ofFn fun b : Fin nR => Array.ofFn fun r : Fin rank =>
    let rowU := uVal[r.val]!
    (Array.range nL).foldl (fun acc a => acc + item rowU (a * nR + b.val) * item xv lIdx[a]!) 0
  let gTabT : FortyBoxArray.Rows := Array.ofFn fun a : Fin nL => Array.ofFn fun r : Fin rank =>
    let rowU := uVal[r.val]!
    (Array.range nR).foldl (fun acc b => acc + item rowU (a.val * nR + b) * item xv rIdx[b]!) 0
  let mut lut : Array Nat := Array.replicate 194481 0
  for i in [:580] do
    lut := lut.set! (fastCode cache[i]!) i
  let w1 := cutWeight1
  let mut colMut : Array Int := Array.replicate 580 0
  for a in [:nL] do
    let wa := cache[lIdx[a]!]!
    let ga := gTabT[a]!
    for b in [:nR] do
      let wb := cache[rIdx[b]!]!
      let fb := fTabT[b]!
      let h := (Array.range rank).foldl (fun acc r => acc + ga[r]! * fb[r]!) 0
      if h != 0 then
        let d := lut[fastCode (fastSort (wa ++ wb))]!
        colMut := colMut.set! d (colMut[d]! + w1 * h)
  let colList ← liftTermElabM <| mkListLit (mkConst ``Int) (colMut.map mkSigned).toList
  let colBody := mkApp2 (mkConst ``Array.mk [.zero]) (mkConst ``Int) colList
  let colName := ns.str "col"
  liftCoreM <| addDecl <| .defnDecl {
    name := colName, levelParams := [],
    type := mkApp (mkConst ``Array [.zero]) (mkConst ``Int),
    value := colBody, hints := .regular 1, safety := .safe
  }
  let colE := mkConst colName
  let sE := mkNatLit s
  let okName := ns.str "ok"
  let okTy ← liftTermElabM <| mkEq (mkApp3 (mkConst ``checkCutDirect) sE uExpr colE) (mkConst ``Bool.true)
  let okPf ← liftTermElabM <| mkEqRefl (mkConst ``Bool.true)
  liftCoreM <| addDecl <| .thmDecl {name := okName, levelParams := [], type := okTy, value := okPf}
  let hsPf ← liftTermElabM do mkDecideProof (← mkAppM ``LE.le #[sE, mkNatLit 10])
  let pf := mkAppN (mkConst ``cut_direct_sound) #[sE, hsPf, uExpr, colE, mkConst okName]
  let ty ← liftTermElabM <| inferType pf
  liftCoreM <| addDecl <| .thmDecl {name := ns, levelParams := [], type := ty, value := pf}

#print axioms cut_direct_sound
end FrontierPriceVB4
