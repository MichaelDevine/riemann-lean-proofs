/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Binary radix trees, list helpers, and the kernel and tap tables of the LF block checker.
   Degree-four port (580 words) of part of `FrontierPriceLF`. -/
import FrontierPriceVB4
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

/-! ### 1. Binary radix trees (`BTree`), fast transpose, and linear-pass list helpers -/

inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)

def splitEvenOdd {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let p := splitEvenOdd rest
    (x :: p.1, y :: p.2)

def BTree.ofList {α : Type} (dflt : α) : ℕ → List α → BTree α
  | 0, l => .leaf (l.headD dflt)
  | d + 1, l =>
    let p := splitEvenOdd l
    .node (BTree.ofList dflt d p.1) (BTree.ofList dflt d p.2)

def BTree.zero : ℕ → BTree ℤ
  | 0 => .leaf 0
  | d + 1 => let z := BTree.zero d; .node z z

def BTree.get {α : Type} : BTree α → ℕ → α
  | .leaf v, _ => v
  | .node l r, k => if k % 2 = 0 then BTree.get l (k / 2) else BTree.get r (k / 2)

def BTree.addInt : ℕ → BTree ℤ → ℕ → ℤ → BTree ℤ
  | 0, .leaf v, _, δ => .leaf (v + δ)
  | d + 1, .node l r, k, δ =>
    if k % 2 = 0 then .node (BTree.addInt d l (k / 2) δ) r
    else .node l (BTree.addInt d r (k / 2) δ)
  | _, t, _, _ => t

def BTree.WF : ℕ → BTree ℤ → Prop
  | 0, .leaf _ => True
  | 0, .node _ _ => False
  | _ + 1, .leaf _ => False
  | d + 1, .node l r => BTree.WF d l ∧ BTree.WF d r

theorem splitEvenOdd_fst {α : Type} : ∀ (l : List α) (m : ℕ),
    (splitEvenOdd l).1[m]? = l[2 * m]?
  | [], _ => by simp [splitEvenOdd]
  | [x], 0 => by simp [splitEvenOdd]
  | [x], _ + 1 => by simp [splitEvenOdd]
  | x :: _ :: _, 0 => by simp [splitEvenOdd]
  | _ :: _ :: rest, m + 1 => by
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2]
    simpa [splitEvenOdd] using splitEvenOdd_fst rest m

theorem splitEvenOdd_snd {α : Type} : ∀ (l : List α) (m : ℕ),
    (splitEvenOdd l).2[m]? = l[2 * m + 1]?
  | [], _ => by simp [splitEvenOdd]
  | [_], _ => by simp [splitEvenOdd]
  | _ :: y :: _, 0 => by simp [splitEvenOdd]
  | _ :: _ :: rest, m + 1 => by
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h2]
    simpa [splitEvenOdd] using splitEvenOdd_snd rest m

theorem BTree.get_ofList {α : Type} (dflt : α) : ∀ (d : ℕ) (l : List α) (k : ℕ),
    k < 2 ^ d → BTree.get (BTree.ofList dflt d l) k = (l[k]?).getD dflt
  | 0, l, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    cases l <;> simp [BTree.ofList, BTree.get, List.headD]
  | d + 1, l, k, hk => by
    have hdiv : k / 2 < 2 ^ d := by rw [Nat.pow_succ] at hk; omega
    simp only [BTree.ofList, BTree.get]
    split_ifs with hmod
    · rw [BTree.get_ofList dflt d _ (k / 2) hdiv, splitEvenOdd_fst]
      congr 2; omega
    · rw [BTree.get_ofList dflt d _ (k / 2) hdiv, splitEvenOdd_snd]
      congr 2; omega

theorem BTree.wf_zero : ∀ d : ℕ, BTree.WF d (BTree.zero d)
  | 0 => trivial
  | d + 1 => ⟨BTree.wf_zero d, BTree.wf_zero d⟩

theorem BTree.get_zero : ∀ (d k : ℕ), BTree.get (BTree.zero d) k = 0
  | 0, _ => rfl
  | d + 1, k => by
    simp only [BTree.zero, BTree.get]
    split_ifs <;> exact BTree.get_zero d (k / 2)

theorem BTree.wf_addInt : ∀ (d : ℕ) (t : BTree ℤ) (idx : ℕ) (δ : ℤ),
    BTree.WF d t → BTree.WF d (BTree.addInt d t idx δ)
  | 0, .leaf _, _, _, _ => trivial
  | 0, .node _ _, _, _, h => False.elim h
  | _ + 1, .leaf _, _, _, h => False.elim h
  | d + 1, .node l r, idx, δ, ⟨hl, hr⟩ => by
    simp only [BTree.addInt]
    split_ifs
    · exact ⟨BTree.wf_addInt d l (idx / 2) δ hl, hr⟩
    · exact ⟨hl, BTree.wf_addInt d r (idx / 2) δ hr⟩

theorem BTree.get_addInt : ∀ (d : ℕ) (t : BTree ℤ) (idx : ℕ) (δ : ℤ) (j : ℕ),
    BTree.WF d t → idx < 2 ^ d → j < 2 ^ d →
    BTree.get (BTree.addInt d t idx δ) j = BTree.get t j + (if idx = j then δ else 0)
  | 0, .leaf v, idx, δ, j, _, hidx, hj => by
    have hi0 : idx = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; simp [BTree.addInt, BTree.get]
  | 0, .node _ _, _, _, _, hwf, _, _ => False.elim hwf
  | _ + 1, .leaf _, _, _, _, hwf, _, _ => False.elim hwf
  | d + 1, .node l r, idx, δ, j, ⟨hwl, hwr⟩, hidx, hj => by
    have hid : idx / 2 < 2 ^ d := by rw [Nat.pow_succ] at hidx; omega
    have hjd : j / 2 < 2 ^ d := by rw [Nat.pow_succ] at hj; omega
    simp only [BTree.addInt]
    by_cases hi : idx % 2 = 0 <;> by_cases hjm : j % 2 = 0
    · simp only [hi, ite_true, BTree.get, hjm]
      rw [BTree.get_addInt d l (idx / 2) δ (j / 2) hwl hid hjd]
      have heq : (idx / 2 = j / 2) ↔ (idx = j) := by omega
      simp only [heq]
    · have hne : idx ≠ j := by omega
      simp [hi, hjm, hne, BTree.get]
    · have hne : idx ≠ j := by omega
      simp [hi, hjm, hne, BTree.get]
    · simp only [hi, ite_false, BTree.get, hjm]
      rw [BTree.get_addInt d r (idx / 2) δ (j / 2) hwr hid hjd]
      have heq : (idx / 2 = j / 2) ↔ (idx = j) := by omega
      simp only [heq]

def transposeL (n : ℕ) : List (List ℤ) → List (List ℤ)
  | [] => List.replicate n []
  | r :: rs => List.zipWith List.cons r (transposeL n rs)

theorem transposeL_length (n : ℕ) : ∀ rows : List (List ℤ), (∀ r ∈ rows, r.length = n) →
    (transposeL n rows).length = n
  | [], _ => by simp [transposeL]
  | r :: rs, h => by
    simp only [transposeL, List.length_zipWith]
    rw [transposeL_length n rs (fun x hx => h x (by simp [hx])), h r (by simp)]
    simp

theorem transposeL_mem_length (n : ℕ) : ∀ (rows : List (List ℤ)),
    (∀ r ∈ rows, r.length = n) → ∀ c ∈ transposeL n rows, c.length = rows.length
  | [], _, c, hc => by
    simp only [transposeL, List.mem_replicate] at hc
    rw [hc.2]; rfl
  | r :: rs, h, c, hc => by
    have hr : r.length = n := h r (by simp)
    have hrs : ∀ x ∈ rs, x.length = n := fun x hx => h x (by simp [hx])
    have hT : (transposeL n rs).length = n := transposeL_length n rs hrs
    simp only [transposeL] at hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    have hk2 : k < (transposeL n rs).length := by simp [List.length_zipWith, hr, hT] at hk; omega
    simp only [List.getElem_zipWith, List.length_cons]
    exact congrArg (· + 1) (transposeL_mem_length n rs hrs _ (List.getElem_mem hk2))

theorem transposeL_getD (n : ℕ) : ∀ rows : List (List ℤ), (∀ r ∈ rows, r.length = n) →
    ∀ i j : ℕ, ((transposeL n rows).getD j []).getD i 0 = (rows.getD i []).getD j 0
  | [], _, _, _ => by
    simp only [transposeL, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> simp
  | r :: rs, h, i, j => by
    have hr : r.length = n := h r (by simp)
    have hrs : ∀ x ∈ rs, x.length = n := fun x hx => h x (by simp [hx])
    have hT : (transposeL n rs).length = n := transposeL_length n rs hrs
    have ih := transposeL_getD n rs hrs
    simp only [transposeL]
    by_cases hj : j < n
    · have hj1 : j < r.length := by omega
      have hj2 : j < (transposeL n rs).length := by omega
      have hz : (List.zipWith List.cons r (transposeL n rs))[j]? =
          some (r[j] :: (transposeL n rs)[j]) := by
        simp [List.getElem?_zipWith, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2]
      simp only [List.getD_eq_getElem?_getD]
      rw [hz, Option.getD_some]
      cases i with
      | zero => simp [List.getElem?_eq_getElem hj1]
      | succ i =>
        have := ih i j
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some] at this
        simpa using this
    · have h1 : (List.zipWith List.cons r (transposeL n rs)).getD j [] = [] := by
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

def mulZero (x y : ℤ) : ℤ := if y == 0 || x == 0 then 0 else x * y

theorem mulZero_eq (x y : ℤ) : mulZero x y = x * y := by
  unfold mulZero
  by_cases hy : (y == 0) = true
  · have hy0 : y = 0 := beq_iff_eq.mp hy; subst hy0; simp
  · by_cases hx : (x == 0) = true
    · have hx0 : x = 0 := beq_iff_eq.mp hx; subst hx0; simp
    · simp [hy, hx]

def dotList : List ℤ → List ℤ → ℤ
  | x :: xs, y :: ys => mulZero x y + dotList xs ys
  | _, _ => 0

theorem dotList_eq_sum : ∀ (xs ys : List ℤ) (n : ℕ),
    xs.length = n → ys.length = n →
    dotList xs ys = ∑ r : Fin n, (xs[r.val]?.getD 0) * (ys[r.val]?.getD 0)
  | [], [], 0, _, _ => by simp [dotList]
  | x :: xs, y :: ys, n + 1, hx, hy => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy
    rw [dotList, mulZero_eq, dotList_eq_sum xs ys n hx hy, Fin.sum_univ_succ]
    simp
  | [], _ :: _, 0, _, hy => by simp at hy
  | _ :: _, [], 0, hx, _ => by simp at hx
  | [], _, _ + 1, hx, _ => by simp at hx
  | _ :: _, [], _ + 1, _, hy => by simp at hy

def vecAddScaled (s : ℤ) : List ℤ → List ℤ → List ℤ
  | a :: as, u :: us => (a + mulZero u s) :: vecAddScaled s as us
  | as, _ => as

theorem vecAddScaled_length (s : ℤ) : ∀ (as us : List ℤ),
    (vecAddScaled s as us).length = as.length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: as, _ :: us => congrArg (· + 1) (vecAddScaled_length s as us)

theorem vecAddScaled_getD (s : ℤ) : ∀ (as us : List ℤ),
    as.length = us.length → ∀ r < as.length,
    ((vecAddScaled s as us)[r]?).getD 0 = (as[r]?).getD 0 + (us[r]?).getD 0 * s
  | [], _, _, r, hr => by simp at hr
  | _ :: _, [], h, _, _ => by simp at h
  | _ :: as, _ :: us, _, 0, _ => by simp [vecAddScaled, mulZero_eq]
  | _ :: as, _ :: us, h, r + 1, hr => by
    have h' : as.length = us.length := by simp at h; exact h
    have hr' : r < as.length := by simp at hr; omega
    simpa [vecAddScaled] using vecAddScaled_getD s as us h' r hr'

/-! ### 2. Precomputed `(kxTab m)` (10×10) and `tapTab` (10×20) for m = 2 -/

def lfCols (B : Option ℕ) : List Column :=
  (List.range 10).flatMap (fun a =>
    let h := (Frontier580WordCache.cache.toList.take 318).filter (fun (w : RawWord) =>
      decide (w.length ≤ (if B.isSome then 2 else 3) ∧ FrontierWords.cost w ≤ min (9 - a) (B.getD 10)))
    let v := match B with
      | none => []
      | some k => (Frontier580WordCache.cache.toList.take 318).filter (fun (w : RawWord) =>
          decide (w.length = 1 ∧ FrontierWords.cost w ≤ min a (10 - k)))
    (h.map (fun w => (⟨a, false, w⟩ : Column))) ++ (v.map (fun w => (⟨a, true, w⟩ : Column))))

theorem lfColumns4_eq (B : Option ℕ) : lfColumns4 B = lfCols B := by
  unfold lfColumns4 lfCols
  rw [Frontier580WordCache.linked, words4_take]
  apply List.flatMap_congr; intro a _
  try dsimp only
  congr 1

def kxVal (m a b : ℕ) : ℤ :=
  intWeight ((if a = b then (10 : ℚ) / FrontierWords.psi else 0) - (m : ℚ)) +
    ((directed a b).map (fun t => intWeight t.1 * mon xField t.2.1)).sum

def tapInt : ℕ → List (ℕ × ℤ)
  | 0 => [(0, (-1469649985303500 : ℤ)), (1, (4408949955910500 : ℤ))]
  | 1 => [(2, (-1959533313738000 : ℤ)), (3, (4408949955910500 : ℤ)), (0, (-2939299970607000 : ℤ)), (1, (-4408949955910500 : ℤ))]
  | 2 => [(4, (-2057509979424900 : ℤ)), (5, (4408949955910500 : ℤ)), (2, (-2449416642172500 : ℤ)), (3, (-4408949955910500 : ℤ))]
  | 3 => [(6, (-2099499979005000 : ℤ)), (7, (4408949955910500 : ℤ)), (4, (-2351439976485600 : ℤ)), (5, (-4408949955910500 : ℤ))]
  | 4 => [(8, (-2122827756549500 : ℤ)), (9, (4408949955910500 : ℤ)), (6, (-2309449976905500 : ℤ)), (7, (-4408949955910500 : ℤ))]
  | 5 => [(10, (-2137672705896000 : ℤ)), (11, (4408949955910500 : ℤ)), (8, (-2286122199361000 : ℤ)), (9, (-4408949955910500 : ℤ))]
  | 6 => [(12, (-2147949978520500 : ℤ)), (13, (4408949955910500 : ℤ)), (10, (-2271277250014500 : ℤ)), (11, (-4408949955910500 : ℤ))]
  | 7 => [(14, (-2155486645111800 : ℤ)), (15, (4408949955910500 : ℤ)), (12, (-2260999977390000 : ℤ)), (13, (-4408949955910500 : ℤ))]
  | 8 => [(16, (-2161249978387500 : ℤ)), (17, (4408949955910500 : ℤ)), (14, (-2253463310798700 : ℤ)), (15, (-4408949955910500 : ℤ))]
  | 9 => [(18, (-2165799978342000 : ℤ)), (19, (4408949955910500 : ℤ)), (16, (-2247699977523000 : ℤ)), (17, (-4408949955910500 : ℤ))]
  | _ => []

def kxDiagInt (m : ℕ) : ℤ := 4408950000000000 - (m : ℤ) * 440894995591050
def kxOffInt (m : ℕ) : ℤ := -((m : ℤ) * 440894995591050)

theorem kxDiagInt_eq (m : ℕ) (hm : m = 1 ∨ m = 2) :
    intWeight ((10 : ℚ) / FrontierWords.psi - (m : ℚ)) = kxDiagInt m := by
  rcases hm with rfl | rfl <;> (unfold intWeight weightScale FrontierWords.psi kxDiagInt; norm_num)

theorem kxOffInt_eq (m : ℕ) (hm : m = 1 ∨ m = 2) : intWeight ((0 : ℚ) - (m : ℚ)) = kxOffInt m := by
  rcases hm with rfl | rfl <;> (unfold intWeight weightScale kxOffInt; norm_num)

theorem tapInt_eq (d : Fin 10) :
    (taps d.val).map (fun cw => (cw.1, intWeight cw.2)) = tapInt d.val := by
  fin_cases d <;> simp only [taps, tapInt, FrontierWords.center, intWeight, weightScale,
    List.map_append, List.map_cons, List.map_nil, ite_true, ite_false] <;> norm_num

def kxFastInt (m a b : ℕ) : ℤ :=
  (if a = b then kxDiagInt m else kxOffInt m) +
    (if b ≤ a then ((tapInt (a - b)).map (fun cw => cw.2 * item xLet cw.1)).sum else 0)

def tapWtInt (d c : ℕ) : ℤ :=
  ((tapInt d).map (fun cw => if cw.1 = c then cw.2 else 0)).sum

def tapWt (d c : ℕ) : ℤ :=
  ((taps d).map (fun cw => if cw.1 = c then intWeight cw.2 else 0)).sum

theorem tapWtInt_eq (d : Fin 10) (c : ℕ) : tapWtInt d.val c = tapWt d.val c := by
  unfold tapWtInt tapWt
  rw [← tapInt_eq d, List.map_map]
  rfl

theorem kxFastInt_eq (m : ℕ) (hm : m = 1 ∨ m = 2) (a b : Fin 10) :
    kxFastInt m a.val b.val =
      intWeight ((if a.val = b.val then (10 : ℚ) / FrontierWords.psi else 0) - (m : ℚ)) +
        (if b.val ≤ a.val then ((taps (a.val - b.val)).map (fun cw => intWeight cw.2 * item xLet cw.1)).sum else 0) := by
  unfold kxFastInt
  congr 1
  · split_ifs with hab
    · exact (kxDiagInt_eq m hm).symm
    · exact (kxOffInt_eq m hm).symm
  · split_ifs with hba
    · have hd : a.val - b.val < 10 := by omega
      rw [← tapInt_eq ⟨a.val - b.val, hd⟩, List.map_map]
      rfl
    · rfl

def kxTabDef (m : ℕ) : FortyBoxArray.Rows := Array.ofFn fun a : Fin 10 => Array.ofFn fun b : Fin 10 => kxFastInt m a.val b.val
def tapTabDef : FortyBoxArray.Rows := Array.ofFn fun d : Fin 10 => Array.ofFn fun c : Fin 20 => tapWtInt d.val c.val

frontier_trial kxTab1 := kxTabDef 1
frontier_trial kxTab2 := kxTabDef 2

/-- The kernel table for centering multiplicity one (Y blocks) or two (Z blocks). -/
def kxTab (m : ℕ) : FortyBoxArray.Rows := if m = 1 then kxTab1 else kxTab2
frontier_trial tapTab := tapTabDef

theorem kxTabOk1 : (List.range 10).all (fun a => (List.range 10).all (fun b =>
    decide (item (row kxTab1 a) b = kxFastInt 1 a b))) = true := by decide +kernel

theorem kxTabOk2 : (List.range 10).all (fun a => (List.range 10).all (fun b =>
    decide (item (row kxTab2 a) b = kxFastInt 2 a b))) = true := by decide +kernel

theorem tapTabOk : (List.range 10).all (fun d => (List.range 20).all (fun c =>
    decide (item (row tapTab d) c = tapWtInt d c))) = true := by decide +kernel

theorem tap_letter_lt {d c : ℕ} {w : ℚ} (h : (c, w) ∈ taps d) (hd : d < 10) : c < 20 := by
  have hw := tap_weight h
  unfold FrontierWords.weight at hw
  omega

theorem tap_letter_lt_two {d c : ℕ} {w : ℚ} (h : (c, w) ∈ taps d) : c < 2 * (d + 1) := by
  have hw := tap_weight h
  unfold FrontierWords.weight at hw
  omega

theorem tapWt_eq_zero_of_ge {d c : ℕ} (hc : 2 * (d + 1) ≤ c) : tapWt d c = 0 := by
  unfold tapWt
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨cw, hcw, rfl⟩ := List.mem_map.mp hx
  have hlt := tap_letter_lt_two hcw
  have hne : cw.1 ≠ c := by omega
  simp [hne]

theorem kxTab_eq (m : ℕ) (hm : m = 1 ∨ m = 2) (a b : Fin 10) :
    item (row (kxTab m) a.val) b.val = kxVal m a.val b.val := by
  have h1 : item (row (kxTab m) a.val) b.val = kxFastInt m a.val b.val := by
    rcases hm with h | h <;> subst h
    · exact of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp kxTabOk1 a.val (List.mem_range.mpr a.isLt)) b.val (List.mem_range.mpr b.isLt))
    · exact of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp kxTabOk2 a.val (List.mem_range.mpr a.isLt)) b.val (List.mem_range.mpr b.isLt))
  rw [h1, kxFastInt_eq m hm a b]
  unfold kxVal directed
  congr 1
  split_ifs with hba
  · simp only [List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro cw hcw
    have hc : cw.1 < 20 := tap_letter_lt hcw (by omega)
    rw [xLet_eq cw.1 hc]
    simp [mon]
  · simp

theorem tapTab_eq (d : Fin 10) (c : Fin 20) : item (row tapTab d.val) c.val = tapWt d.val c.val := by
  have hrow := List.all_eq_true.mp tapTabOk d.val (List.mem_range.mpr d.isLt)
  have h1 := of_decide_eq_true (List.all_eq_true.mp hrow c.val (List.mem_range.mpr c.isLt))
  rw [h1, tapWtInt_eq d c.val]

theorem taps_sum_by_letter (d : ℕ) (hd : d < 10) (f : ℕ → ℤ) :
    ((taps d).map (fun cw => intWeight cw.2 * f cw.1)).sum =
      ∑ c : Fin 20, tapWt d c.val * f c.val := by
  unfold tapWt
  have h1 (cw : ℕ × ℚ) (hcw : cw ∈ taps d) :
      intWeight cw.2 * f cw.1 = ∑ c : Fin 20, (if cw.1 = c.val then intWeight cw.2 else 0) * f c.val := by
    have hc : cw.1 < 20 := tap_letter_lt hcw hd
    have he (c : Fin 20) : (if cw.1 = c.val then intWeight cw.2 else 0) * f c.val =
        if c = ⟨cw.1, hc⟩ then intWeight cw.2 * f cw.1 else 0 := by
      by_cases h : c = ⟨cw.1, hc⟩
      · subst h; simp
      · have hne : cw.1 ≠ c.val := fun e => h (Fin.ext e.symm)
        simp [h, hne]
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hmap : ∀ l : List (ℕ × ℚ), (∀ x ∈ l, x ∈ taps d) →
      (l.map (fun cw => intWeight cw.2 * f cw.1)).sum =
      ∑ c : Fin 20, (l.map (fun cw => if cw.1 = c.val then intWeight cw.2 else 0)).sum * f c.val := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      rw [ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)), h1 x (hl x (by simp))]
  exact hmap (taps d) (fun _ h => h)

theorem index_singleton (c : Fin 20) : (index4 [c.val]).val = c.val + 1 := by
  have hall : (Frontier580WordCache.cache.toList.drop 1).take 20 =
      (List.range 20).map (fun k => [k]) := by decide +kernel
  have hget := congrArg (fun l : List RawWord => (l[c.val]?).getD []) hall
  simp only [List.getElem?_take_of_lt c.isLt, List.getElem?_drop, Nat.add_comm 1 c.val,
    Array.getElem?_toList, List.getElem?_map, List.getElem?_range c.isLt, Option.map_some, Option.getD_some] at hget
  exact congrArg Fin.val (index4_eq_of_fastSort (k := ⟨c.val + 1, by omega⟩) (by simpa [fastSort, insSort] using hget.symm))

theorem index_cache_eq (i : N4) : index4 (indexedWord4 i) = i := index4_indexed i

#print axioms kxTab_eq
#print axioms tapTab_eq
#print axioms taps_sum_by_letter
#print axioms index_singleton
end FrontierPriceLF4
