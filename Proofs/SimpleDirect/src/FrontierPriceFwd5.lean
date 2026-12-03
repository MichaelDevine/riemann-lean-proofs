/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Fast integer checkers for the Option 5 forward regrouping cone:
   1. Pointwise quadratic-form bridges (`posDef_quad_nonneg` on `Fin 580` and
      `posDef579_quad_nonneg` on `Fin 579` for vectors vanishing at index 0).
   2. Base-9 multiset code (`abelCode`) with elementary left-inverse injectivity on
      sorted degree-`<= 8` words.
   3. Zero-trie pre-indexed delta-plan bucket checker discharging `supR`, `supS`,
      and `out` via `O(1)`-overhead `BTree` accumulation and row-sliced partition checks.
   4. Fast `Strict` radix-tree `LfwdS` checker (`lfwdS_eq_of_check`). -/
import Frontier580ProductHelper
import FrontierPriceLF4
import CrossStratumOutDegree
import Frontier318RowSurplus

namespace FrontierPriceFwd5
open Frontier580 Frontier580Structural FrontierPriceVB4 FrontierPriceLF4 Frontier580ProductHelper
open FrontierWords BigOperators
open Frontier318 (RawWord sorted)
open Frontier318Finite (rationalTable toReal)
open FortyBoxArray

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ### 1. Pointwise quadratic-form bridges from `Matrix.PosDef` (`Fin 580` and `Fin 579`) -/

theorem posDef_quad_nonneg {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (x : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, P i j * (x i * x j) := by
  let xf : Fin n →₀ ℝ := Finsupp.equivFunOnFinite.symm x
  have h := hP.posSemidef.2 xf
  have heq : xf.sum (fun i xi => xf.sum (fun j xj => star xi * P i j * xj)) =
      ∑ i : Fin n, ∑ j : Fin n, P i j * (x i * x j) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    apply Finset.sum_congr rfl; intro i _
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    apply Finset.sum_congr rfl; intro j _
    have hxf (k : Fin n) : xf k = x k := rfl
    rw [hxf i, hxf j]
    simp only [star_trivial]
    ring
  linarith

theorem posDef579_quad_nonneg {S W : Matrix N4 N4 ℝ} {Q1 : Matrix (Fin 579) (Fin 579) ℝ}
    (hQ1 : Q1.PosDef)
    (hsub : ∀ i j : Fin 579, S i.succ j.succ - W i.succ j.succ = Q1 i j)
    (y : N4 → ℝ) (hy0 : y 0 = 0) :
    0 ≤ ∑ i : N4, ∑ j : N4, (S i j - W i j) * (y i * y j) := by
  let y1 : Fin 579 → ℝ := fun i => y i.succ
  have hpos := posDef_quad_nonneg hQ1 y1
  have heq : (∑ i : Fin 580, ∑ j : Fin 580, (S i j - W i j) * (y i * y j)) =
      ∑ i : Fin 579, ∑ j : Fin 579, Q1 i j * (y1 i * y1 j) := by
    rw [Fin.sum_univ_succ]
    have h0 : (∑ j : Fin 580, (S 0 j - W 0 j) * (y 0 * y j)) = 0 := by
      simp [hy0]
    rw [h0, zero_add]
    apply Finset.sum_congr rfl; intro i _
    rw [Fin.sum_univ_succ]
    simp only [hy0, mul_zero, zero_add, hsub i, y1]
  linarith

/-! ### 2. Base-9 multiset code (`abelCode`) and elementary injectivity on `prodKey` -/

def abelFrom (c : ℕ) (u : RawWord) : ℕ :=
  (u.map (fun x => 9 ^ (x - c))).sum

def abelCode (u : RawWord) : ℕ := abelFrom 0 u

theorem abelCode_append (u v : RawWord) : abelCode (u ++ v) = abelCode u + abelCode v := by
  simp [abelCode, abelFrom, List.map_append, List.sum_append]

theorem abelCode_perm {u v : RawWord} (h : u.Perm v) : abelCode u = abelCode v := by
  unfold abelCode abelFrom
  exact (h.map _).sum_eq

theorem abelCode_prodKey (i j : N4) :
    abelCode (prodKey i j) = abelCode (indexedWord4 i) + abelCode (indexedWord4 j) := by
  rw [abelCode_perm (prodKey_perm i j), abelCode_append]

def countDrop (c : ℕ) : RawWord → ℕ × RawWord
  | [] => (0, [])
  | x :: xs =>
    if x = c then
      let p := countDrop c xs
      (p.1 + 1, p.2)
    else (0, x :: xs)

private theorem countDrop_spec (c : ℕ) :
    ∀ (u : RawWord), u.Pairwise (· ≤ ·) → (∀ x ∈ u, c ≤ x) →
      let p := countDrop c u
      u = List.replicate p.1 c ++ p.2 ∧
      p.1 ≤ u.length ∧
      p.2.length ≤ u.length ∧
      p.2.Pairwise (· ≤ ·) ∧
      ∀ y ∈ p.2, c + 1 ≤ y
  | [], _, _ => by simp [countDrop]
  | x :: xs, hpw, hge => by
    obtain ⟨hx_le, hpw_xs⟩ := List.pairwise_cons.mp hpw
    by_cases hxc : x = c
    · subst hxc
      have ih := countDrop_spec x xs hpw_xs (fun y hy => hge y (List.mem_cons_of_mem _ hy))
      simp only [countDrop, ite_true, List.length_cons] at ih ⊢
      refine ⟨?_, by omega, by omega, ih.2.2.2.1, ih.2.2.2.2⟩
      rw [List.replicate_succ, List.cons_append, ← ih.1]
    · simp only [countDrop, hxc, ite_false]
      have hxc_gt : c + 1 ≤ x := by
        have := hge x (by simp)
        omega
      refine ⟨by simp, by omega, le_rfl, hpw, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hxc_gt
      · have := hx_le y hy'
        omega

private theorem abelFrom_replicate (c : ℕ) : ∀ m : ℕ, abelFrom c (List.replicate m c) = m
  | 0 => rfl
  | m + 1 => by
    simp only [abelFrom, List.replicate_succ, List.map_cons, List.sum_cons, Nat.sub_self, Nat.pow_zero]
    have ih := abelFrom_replicate c m
    unfold abelFrom at ih
    omega

private theorem abelFrom_shift (c : ℕ) :
    ∀ (zs : RawWord), (∀ y ∈ zs, c + 1 ≤ y) → abelFrom c zs = 9 * abelFrom (c + 1) zs
  | [], _ => rfl
  | y :: ys, h => by
    have hy : c + 1 ≤ y := h y (by simp)
    have ih := abelFrom_shift c ys (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hpow : 9 ^ (y - c) = 9 * 9 ^ (y - (c + 1)) := by
      have hsub : y - c = (y - (c + 1)) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      ring
    unfold abelFrom at ih ⊢
    simp only [List.map_cons, List.sum_cons, hpow, ih]
    ring

def decodeAbelAux : ℕ → ℕ → ℕ → RawWord
  | 0, _, _ => []
  | k + 1, c, z => List.replicate (z % 9) c ++ decodeAbelAux k (c + 1) (z / 9)

private theorem decodeAbelAux_leftInv :
    ∀ (k c : ℕ) (u : RawWord),
      u.Pairwise (· ≤ ·) → u.length ≤ 8 → (∀ x ∈ u, c ≤ x ∧ x < c + k) →
      decodeAbelAux k c (abelFrom c u) = u
  | 0, c, u, _, _, hmem => by
    cases u with
    | nil => rfl
    | cons x _ =>
      have hx := hmem x (by simp)
      omega
  | k + 1, c, u, hpw, hlen, hmem => by
    have hcd := countDrop_spec c u hpw (fun x hx => (hmem x hx).1)
    set m := (countDrop c u).1
    set zs := (countDrop c u).2
    have hu_eq : u = List.replicate m c ++ zs := hcd.1
    have hm_le : m ≤ 8 := le_trans hcd.2.1 hlen
    have hzs_len : zs.length ≤ 8 := le_trans hcd.2.2.1 hlen
    have hzs_pw : zs.Pairwise (· ≤ ·) := hcd.2.2.2.1
    have hzs_ge : ∀ y ∈ zs, c + 1 ≤ y := hcd.2.2.2.2
    have hzs_mem : ∀ y ∈ zs, c + 1 ≤ y ∧ y < (c + 1) + k := by
      intro y hy
      have hy_u : y ∈ u := by rw [hu_eq]; exact List.mem_append_right _ hy
      exact ⟨hzs_ge y hy, by have := (hmem y hy_u).2; omega⟩
    have hab : abelFrom c u = m + 9 * abelFrom (c + 1) zs := by
      conv_lhs => rw [hu_eq]
      simp only [abelFrom, List.map_append, List.sum_append]
      change abelFrom c (List.replicate m c) + abelFrom c zs = _
      rw [abelFrom_replicate, abelFrom_shift c zs hzs_ge]
      rfl
    have hmod : (m + 9 * abelFrom (c + 1) zs) % 9 = m := by omega
    have hdiv : (m + 9 * abelFrom (c + 1) zs) / 9 = abelFrom (c + 1) zs := by omega
    simp only [decodeAbelAux, hab, hmod, hdiv]
    rw [decodeAbelAux_leftInv k (c + 1) zs hzs_pw hzs_len hzs_mem, ← hu_eq]

private theorem prodKey_props (i j : N4) :
    (prodKey i j).Pairwise (· ≤ ·) ∧ (prodKey i j).length ≤ 8 ∧ ∀ x ∈ prodKey i j, x < 20 := by
  have hpw : (prodKey i j).Pairwise (· ≤ ·) := by
    simpa only [prodKey, sorted, decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun (a b : ℕ) => decide (a ≤ b))
        (by intro a b c; simp only [decide_eq_true_eq]; omega)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
        (indexedWord4 i ++ indexedWord4 j))
  have hl1 := length_le4 (indexedWord4_mem i)
  have hl2 := length_le4 (indexedWord4_mem j)
  have hlen : (prodKey i j).length ≤ 8 := by rw [prodKey_length]; omega
  have hv1 := listed_valid4 (indexedWord4_mem i)
  have hv2 := listed_valid4 (indexedWord4_mem j)
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv1 hv2
  refine ⟨hpw, hlen, fun x hx => ?_⟩
  have hx' : x ∈ indexedWord4 i ++ indexedWord4 j := (prodKey_perm i j).mem_iff.mp hx
  rcases List.mem_append.mp hx' with h | h
  · exact hv1.1 x h
  · exact hv2.1 x h

theorem prodKey_eq_iff_abelCode (i j i' j' : N4) :
    prodKey i j = prodKey i' j' ↔ abelCode (prodKey i j) = abelCode (prodKey i' j') := by
  constructor
  · intro h; rw [h]
  · intro hab
    obtain ⟨hpw1, hlen1, hlt1⟩ := prodKey_props i j
    obtain ⟨hpw2, hlen2, hlt2⟩ := prodKey_props i' j'
    have hd1 := decodeAbelAux_leftInv 20 0 (prodKey i j) hpw1 hlen1 (fun x hx => ⟨Nat.zero_le x, hlt1 x hx⟩)
    have hd2 := decodeAbelAux_leftInv 20 0 (prodKey i' j') hpw2 hlen2 (fun x hx => ⟨Nat.zero_le x, hlt2 x hx⟩)
    change decodeAbelAux 20 0 (abelCode (prodKey i j)) = prodKey i j at hd1
    change decodeAbelAux 20 0 (abelCode (prodKey i' j')) = prodKey i' j' at hd2
    rw [← hd1, ← hd2, hab]


/-! ### 3. Zero-trie pre-indexed delta-plan bucket checker for `supR`, `supS`, and `out` -/

theorem prodKey_comm (i j : N4) : prodKey i j = prodKey j i := by
  unfold prodKey
  exact sorted_perm_eq List.perm_append_comm

theorem sym_prodKey_sum (W : Matrix N4 N4 ℤ) (hsym : W.transpose = W) (u : RawWord) :
    (∑ i : N4, ∑ j : N4, if prodKey i j = u then W i j else 0) =
    ∑ i : N4, ∑ j : N4,
      if i.val ≤ j.val ∧ prodKey i j = u then
        (if i.val = j.val then W i j else W i j + W i j)
      else 0 := by
  have hsplit (f : N4 → N4 → ℤ) :
      (∑ i : N4, ∑ j : N4, f i j) =
        (∑ i : N4, ∑ j : N4, if i.val < j.val then f i j else 0) +
        (∑ i : N4, ∑ j : N4, if i.val = j.val then f i j else 0) +
        (∑ i : N4, ∑ j : N4, if j.val < i.val then f i j else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have h1 : ¬(i.val = j.val) := by omega
      have h2 : ¬(j.val < i.val) := by omega
      simp [hlt, h1, h2]
    · have h1 : ¬(i.val < j.val) := by omega
      simp [heq, h1]
    · have h1 : ¬(i.val < j.val) := by omega
      have h2 : ¬(i.val = j.val) := by omega
      simp [hgt, h1, h2]
  rw [hsplit]
  have hgt_eq :
      (∑ i : N4, ∑ j : N4, if j.val < i.val then (if prodKey i j = u then W i j else 0) else 0) =
      (∑ i : N4, ∑ j : N4, if i.val < j.val then (if prodKey i j = u then W i j else 0) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have hw : W j i = W i j := by
      have h := congrFun (congrFun hsym i) j
      simpa [Matrix.transpose_apply] using h
    rw [prodKey_comm j i, hw]
  rw [hgt_eq]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  by_cases hp : prodKey i j = u
  · rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hle : i.val ≤ j.val := by omega
      have hne : ¬(i.val = j.val) := by omega
      simp [hp, hlt, hle, hne]
    · simp [hp, heq]
    · have h1 : ¬(i.val < j.val) := by omega
      have h2 : ¬(i.val = j.val) := by omega
      have h3 : ¬(i.val ≤ j.val) := by omega
      simp [hp, h1, h2, h3]
  · simp [hp]

def checkSym580 (tab : FortyBoxArray.Rows) : Bool :=
  Nat.beq tab.toList.length 580 &&
  tab.toList.all (fun r => Nat.beq r.toList.length 580) &&
  eqMatIntH (tab.toList.map Array.toList) (transposeLH 580 (tab.toList.map Array.toList))

theorem sym_of_check580 (tab : FortyBoxArray.Rows) (h : checkSym580 tab = true) :
    tab.toList.length = 580 ∧
    (∀ r ∈ tab.toList, r.toList.length = 580) ∧
    (FortyBoxArray.read tab : Matrix N4 N4 ℤ).transpose = FortyBoxArray.read tab := by
  simp only [checkSym580, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  have hr : ∀ r ∈ tab.toList, r.size = 580 := fun r hm => by simpa using h.1.2 r hm
  exact (read_transpose_of_listsH tab tab 580 580 hr (eqMatIntH_eq h.2)).symm

def btreeGetFast {α : Type} : BTree α → ℕ → α
  | .leaf v, _ => v
  | .node l r, k => if Nat.beq (k % 2) 0 then btreeGetFast l (k / 2) else btreeGetFast r (k / 2)

private theorem btreeGetFast_eq {α : Type} : ∀ (t : BTree α) (k : ℕ),
    btreeGetFast t k = BTree.get t k
  | .leaf _, _ => rfl
  | .node l r, k => by
    simp only [btreeGetFast, BTree.get]
    by_cases hk : k % 2 = 0
    · simp [hk, btreeGetFast_eq l (k / 2)]
    · have hbf : Nat.beq (k % 2) 0 = false := Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using hk)
      simp [hk, hbf, btreeGetFast_eq r (k / 2)]

def strictZeroTree : ℕ → StrictH (BTree ℤ)
  | 0 => .val (.leaf 0)
  | d + 1 =>
    match strictZeroTree d with
    | .val z => .val (.node z z)
    | .dummy => .dummy

private theorem strictZeroTree_eq : ∀ d : ℕ, strictZeroTree d = .val (BTree.zero d)
  | 0 => rfl
  | d + 1 => by simp [strictZeroTree, strictZeroTree_eq d, BTree.zero]

def strictAddIntZ : ℕ → ℕ → ℤ → BTree ℤ → StrictH (BTree ℤ)
  | 0, _, δ, .leaf v =>
    match forceIntH (Int.add v δ) with
    | .val v' => .val (.leaf v')
    | .dummy => .dummy
  | d + 1, k, δ, .node l r =>
    if Nat.beq (k % 2) 0 then
      match strictAddIntZ d (k / 2) δ l with
      | .val l' => .val (.node l' r)
      | .dummy => .dummy
    else
      match strictAddIntZ d (k / 2) δ r with
      | .val r' => .val (.node l r')
      | .dummy => .dummy
  | _, _, _, t => .val t

private theorem strictAddIntZ_eq : ∀ (d k : ℕ) (δ : ℤ) (t : BTree ℤ),
    BTree.WF d t → strictAddIntZ d k δ t = .val (BTree.addInt d t k δ)
  | 0, k, δ, .leaf v, _ => by
    simp [strictAddIntZ, forceIntH_eq, BTree.addInt, show Int.add v δ = v + δ from rfl]
  | 0, _, _, .node _ _, h => False.elim h
  | _ + 1, _, _, .leaf _, h => False.elim h
  | d + 1, k, δ, .node l r, ⟨hl, hr⟩ => by
    simp only [strictAddIntZ, BTree.addInt]
    by_cases hk : k % 2 = 0
    · simp [hk, strictAddIntZ_eq d (k / 2) δ l hl]
    · have hbf : Nat.beq (k % 2) 0 = false := Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using hk)
      simp [hk, hbf, strictAddIntZ_eq d (k / 2) δ r hr]

def btreeAllZero : BTree ℤ → Bool
  | .leaf v => eqIntH v 0
  | .node l r => btreeAllZero l && btreeAllZero r

private theorem btreeAllZero_get : ∀ (t : BTree ℤ) (k : ℕ),
    btreeAllZero t = true → BTree.get t k = 0
  | .leaf _, _, h => eqIntH_eq h
  | .node l r, k, h => by
    simp only [btreeAllZero, Bool.and_eq_true] at h
    simp only [BTree.get]
    split_ifs
    · exact btreeAllZero_get l (k / 2) h.1
    · exact btreeAllZero_get r (k / 2) h.2

def btreeMatchList (t : BTree ℤ) : ℕ → List ℤ → Bool
  | _, [] => true
  | off, v :: vs => eqIntH (btreeGetFast t off) v && btreeMatchList t (off + 1) vs

private theorem btreeMatchList_spec (t : BTree ℤ) : ∀ (off : ℕ) (vs : List ℤ),
    btreeMatchList t off vs = true →
    ∀ k < vs.length, BTree.get t (off + k) = (vs[k]?).getD 0
  | _, [], _, k, hk => by simp at hk
  | off, v :: vs, h, 0, _ => by
    simp only [btreeMatchList, Bool.and_eq_true] at h
    simpa [btreeGetFast_eq] using eqIntH_eq h.1
  | off, _ :: vs, h, k + 1, hk => by
    simp only [btreeMatchList, Bool.and_eq_true] at h
    have ih := btreeMatchList_spec t (off + 1) vs h.2 k (by simpa using hk)
    rw [show off + 1 + k = off + (k + 1) by omega] at ih
    simpa using ih

abbrev DecEntry := ℕ × Bool × ℕ
abbrev WMeta3 := ℕ × ℕ × ℕ
abbrev LC := ℕ × ℕ

def dropGen {α : Type} : ℕ → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, _ :: xs => dropGen k xs

private theorem dropGen_eq {α : Type} : ∀ (k : ℕ) (xs : List α), dropGen k xs = xs.drop k
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: xs => dropGen_eq k xs

def decodePlanRow : ℕ → List ℤ → List DecEntry
  | _, [] => []
  | cur, (.ofNat code) :: ps =>
    let skip := code / 32768
    let diag := Nat.beq ((code / 16384) % 2) 1
    let bid := code % 16384
    let j := cur + skip
    (j, diag, bid) :: decodePlanRow (j + 1) ps
  | _, (.negSucc _) :: _ => []

def scanDeltaRow (d : ℕ) : List ℤ → List ℤ → BTree ℤ → StrictH (BTree ℤ)
  | _, [], t => .val t
  | rL, (.ofNat code) :: ps, t =>
    let skip := code / 32768
    let diag := Nat.beq ((code / 16384) % 2) 1
    let bid := code % 16384
    match dropGen skip rL with
    | vr :: rRest =>
      let term := if diag then vr else Int.add vr vr
      match strictAddIntZ d bid term t with
      | .val t' => scanDeltaRow d rRest ps t'
      | .dummy => .dummy
    | [] => .dummy
  | _, (.negSucc _) :: _, _ => .dummy

private theorem scanDeltaRow_spec (d : ℕ) (fullRow : List ℤ) :
    ∀ (cur : ℕ) (pL : List ℤ) (t t' : BTree ℤ),
      BTree.WF d t →
      scanDeltaRow d (fullRow.drop cur) pL t = .val t' →
      (∀ e ∈ decodePlanRow cur pL, e.2.2 < 2 ^ d) →
      BTree.WF d t' ∧
      ∀ bid < 2 ^ d, BTree.get t' bid = BTree.get t bid +
        ((decodePlanRow cur pL).map (fun e =>
          if e.2.2 = bid then
            let v := (fullRow[e.1]?).getD 0
            if e.2.1 then v else v + v
          else 0)).sum
  | cur, [], t, t', hwf, hs, _ => by
    simp only [scanDeltaRow, StrictH.val.injEq] at hs
    subst hs
    exact ⟨hwf, fun _ _ => by simp [decodePlanRow]⟩
  | _, (.negSucc _) :: _, _, _, _, hs, _ => by simp [scanDeltaRow] at hs
  | cur, (.ofNat code) :: ps, t, t', hwf, hs, hmem => by
    simp only [scanDeltaRow, dropGen_eq, List.drop_drop] at hs
    set skip := code / 32768
    set diag := Nat.beq ((code / 16384) % 2) 1
    set bid := code % 16384
    set j := cur + skip
    cases hd : fullRow.drop j with
    | nil => rw [hd] at hs; simp at hs
    | cons vr rRest =>
      rw [hd] at hs
      have hj : j < fullRow.length := by
        by_contra hge
        have : fullRow.drop j = [] := List.drop_eq_nil_of_le (by omega)
        rw [this] at hd; cases hd
      have hcons := List.drop_eq_getElem_cons hj
      rw [hd] at hcons
      injection hcons with hvr hrRest
      subst hvr; subst hrRest
      set term : ℤ := if diag then fullRow[j] else Int.add fullRow[j] fullRow[j]
      have hbid : bid < 2 ^ d := hmem (j, diag, bid) (by simp [decodePlanRow, j, diag, bid, skip])
      dsimp only at hs
      change (match strictAddIntZ d bid term t with
        | .val t' => scanDeltaRow d (fullRow.drop (j + 1)) ps t'
        | .dummy => .dummy) = .val t' at hs
      rw [strictAddIntZ_eq d bid term t hwf] at hs
      dsimp only at hs
      have hwfMid : BTree.WF d (BTree.addInt d t bid term) := BTree.wf_addInt d t bid term hwf
      obtain ⟨hwfFin, hgetFin⟩ := scanDeltaRow_spec d fullRow (j + 1) ps (BTree.addInt d t bid term) t'
        hwfMid hs (fun e he => hmem e (by simp [decodePlanRow, j, skip, he]))
      refine ⟨hwfFin, fun b hb => ?_⟩
      have hterm : term = (if diag then fullRow[j] else fullRow[j] + fullRow[j]) := by
        simp [term, show Int.add fullRow[j] fullRow[j] = fullRow[j] + fullRow[j] from rfl]
      rw [hgetFin b hb, BTree.get_addInt d t bid term b hwf hbid hb, hterm]
      dsimp only [bid, j, diag, skip] at hj ⊢
      simp only [decodePlanRow, List.map_cons, List.sum_cons, List.getElem?_eq_getElem hj, Option.getD_some]
      ring

def scanDeltaAll (d : ℕ) : List (Array ℤ) → List (Array ℤ) → BTree ℤ → StrictH (BTree ℤ)
  | _, [], t => .val t
  | rRow :: rRows, pRow :: pRows, t =>
    match scanDeltaRow d rRow.toList pRow.toList t with
    | .val t' => scanDeltaAll d rRows pRows t'
    | .dummy => .dummy
  | [], _ :: _, _ => .dummy

private theorem scanDeltaAll_spec (d : ℕ) :
    ∀ (rRows pRows : List (Array ℤ)) (t t' : BTree ℤ),
      BTree.WF d t →
      scanDeltaAll d rRows pRows t = .val t' →
      (∀ i < pRows.length, ∀ e ∈ decodePlanRow 0 ((pRows[i]?).getD #[]).toList, e.2.2 < 2 ^ d) →
      BTree.WF d t' ∧
      ∀ bid < 2 ^ d, BTree.get t' bid = BTree.get t bid +
        ((List.range pRows.length).map (fun i =>
          let rL := ((rRows[i]?).getD #[]).toList
          let pL := ((pRows[i]?).getD #[]).toList
          ((decodePlanRow 0 pL).map (fun e =>
            if e.2.2 = bid then
              let v := (rL[e.1]?).getD 0
              if e.2.1 then v else v + v
            else 0)).sum)).sum
  | _, [], t, t', hwf, hs, _ => by
    simp only [scanDeltaAll, StrictH.val.injEq] at hs
    subst hs; exact ⟨hwf, fun _ _ => by simp⟩
  | [], _ :: _, _, _, _, hs, _ => by simp [scanDeltaAll] at hs
  | rRow :: rRows, pRow :: pRows, t, t', hwf, hs, hmem => by
    unfold scanDeltaAll at hs
    cases hrow : scanDeltaRow d rRow.toList pRow.toList t with
    | dummy => rw [hrow] at hs; simp at hs
    | val tMid =>
      rw [hrow] at hs
      have hrow0 : scanDeltaRow d (rRow.toList.drop 0) pRow.toList t = .val tMid := hrow
      obtain ⟨hwfMid, hgetMid⟩ := scanDeltaRow_spec d rRow.toList 0 pRow.toList t tMid hwf hrow0
        (fun e he => hmem 0 (by simp) e (by simpa using he))
      obtain ⟨hwfFin, hgetFin⟩ := scanDeltaAll_spec d rRows pRows tMid t' hwfMid hs
        (fun i hi e he => hmem (i + 1) (by simp; omega) e (by simpa using he))
      refine ⟨hwfFin, fun b hb => ?_⟩
      rw [hgetFin b hb, hgetMid b hb]
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
        List.map_map, Function.comp_def, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
      ring

def checkDeltaZero (d : ℕ) (tab plan : FortyBoxArray.Rows) : Bool :=
  match strictZeroTree d with
  | .dummy => false
  | .val z =>
    match scanDeltaAll d tab.toList plan.toList z with
    | .dummy => false
    | .val fin => btreeAllZero fin

def checkDeltaMatch (d : ℕ) (tab plan : FortyBoxArray.Rows) (outVec : Array ℤ) : Bool :=
  match strictZeroTree d with
  | .dummy => false
  | .val z =>
    match scanDeltaAll d tab.toList plan.toList z with
    | .dummy => false
    | .val fin => btreeMatchList fin 0 outVec.toList

private theorem checkDeltaZero_spec (d : ℕ) (tab plan : FortyBoxArray.Rows)
    (hok : checkDeltaZero d tab plan = true)
    (hbnd : ∀ i < plan.toList.length, ∀ e ∈ decodePlanRow 0 ((plan.toList[i]?).getD #[]).toList, e.2.2 < 2 ^ d)
    (bid : ℕ) (hbid : bid < 2 ^ d) :
    ((List.range plan.toList.length).map (fun i =>
      let rL := ((tab.toList[i]?).getD #[]).toList
      let pL := ((plan.toList[i]?).getD #[]).toList
      ((decodePlanRow 0 pL).map (fun e =>
        if e.2.2 = bid then
          let v := (rL[e.1]?).getD 0
          if e.2.1 then v else v + v
        else 0)).sum)).sum = 0 := by
  unfold checkDeltaZero at hok
  rw [strictZeroTree_eq] at hok
  dsimp only at hok
  cases hs : scanDeltaAll d tab.toList plan.toList (BTree.zero d) with
  | dummy => rw [hs] at hok; cases hok
  | val fin =>
    rw [hs] at hok
    obtain ⟨_, hget⟩ := scanDeltaAll_spec d tab.toList plan.toList (BTree.zero d) fin (BTree.wf_zero d) hs hbnd
    have hz := btreeAllZero_get fin bid hok
    have hg := hget bid hbid
    rw [hz, BTree.get_zero, zero_add] at hg
    exact hg.symm

private theorem checkDeltaMatch_spec (d : ℕ) (tab plan : FortyBoxArray.Rows) (outVec : Array ℤ)
    (hok : checkDeltaMatch d tab plan outVec = true)
    (hbnd : ∀ i < plan.toList.length, ∀ e ∈ decodePlanRow 0 ((plan.toList[i]?).getD #[]).toList, e.2.2 < 2 ^ d)
    (bid : ℕ) (hbid : bid < 2 ^ d) (hlen : bid < outVec.toList.length) :
    ((List.range plan.toList.length).map (fun i =>
      let rL := ((tab.toList[i]?).getD #[]).toList
      let pL := ((plan.toList[i]?).getD #[]).toList
      ((decodePlanRow 0 pL).map (fun e =>
        if e.2.2 = bid then
          let v := (rL[e.1]?).getD 0
          if e.2.1 then v else v + v
        else 0)).sum)).sum = (outVec.toList[bid]?).getD 0 := by
  unfold checkDeltaMatch at hok
  rw [strictZeroTree_eq] at hok
  dsimp only at hok
  cases hs : scanDeltaAll d tab.toList plan.toList (BTree.zero d) with
  | dummy => rw [hs] at hok; cases hok
  | val fin =>
    rw [hs] at hok
    obtain ⟨_, hget⟩ := scanDeltaAll_spec d tab.toList plan.toList (BTree.zero d) fin (BTree.wf_zero d) hs hbnd
    have hm := btreeMatchList_spec fin 0 outVec.toList hok bid hlen
    simp only [Nat.zero_add] at hm
    have hg := hget bid hbid
    rw [hm, BTree.get_zero, zero_add] at hg
    exact hg.symm

/-! #### Plan `abelCode` homogeneity and strict monotonicity checkers -/

def incZFrom (prev : ℕ) : List ℤ → Bool
  | [] => true
  | (.ofNat b) :: rest => Nat.blt prev b && incZFrom b rest
  | (.negSucc _) :: _ => false

def incZList : List ℤ → Bool
  | [] => true
  | (.ofNat a) :: rest => incZFrom a rest
  | (.negSucc _) :: _ => false

private theorem incZFrom_spec : ∀ (prev : ℕ) (zs : List ℤ),
    incZFrom prev zs = true →
    (∀ z ∈ zs, 0 ≤ z) ∧ (∀ y ∈ zs.map Int.toNat, prev < y) ∧ (zs.map Int.toNat).Pairwise (· < ·)
  | _, [], _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h, List.Pairwise.nil⟩
  | _, (.negSucc _) :: _, h => by simp [incZFrom] at h
  | prev, (.ofNat b) :: rest, h => by
    simp only [incZFrom, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hnn, hgt, hpw⟩ := incZFrom_spec b rest h.2
    simp only [List.map_cons, Int.toNat]
    refine ⟨fun z hz => ?_, fun y hy => ?_, List.pairwise_cons.mpr ⟨hgt, hpw⟩⟩
    · rcases List.mem_cons.mp hz with rfl | hm
      · exact Int.natCast_nonneg b
      · exact hnn z hm
    · rcases List.mem_cons.mp hy with rfl | hm
      · exact h.1
      · exact lt_trans h.1 (hgt y hm)

private theorem incZList_spec (zs : List ℤ) (h : incZList zs = true) :
    (∀ z ∈ zs, 0 ≤ z) ∧ (zs.map Int.toNat).Pairwise (· < ·) := by
  cases zs with
  | nil => exact ⟨fun _ hm => by simp at hm, List.Pairwise.nil⟩
  | cons z rest =>
    cases z with
    | negSucc _ => simp [incZList] at h
    | ofNat a =>
      simp only [incZList] at h
      obtain ⟨hnn, hgt, hpw⟩ := incZFrom_spec a rest h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hm
        · exact Int.natCast_nonneg a
        · exact hnn x hm
      · simp only [List.map_cons, Int.toNat]
        exact List.pairwise_cons.mpr ⟨hgt, hpw⟩

private theorem splitEvenOdd_map {α β : Type} (f : α → β) : ∀ l : List α,
    (splitEvenOdd l).1.map f = (splitEvenOdd (l.map f)).1 ∧
    (splitEvenOdd l).2.map f = (splitEvenOdd (l.map f)).2
  | [] => ⟨rfl, rfl⟩
  | [_] => ⟨rfl, rfl⟩
  | _ :: _ :: rest => by
    obtain ⟨ih1, ih2⟩ := splitEvenOdd_map f rest
    simp only [splitEvenOdd, List.map_cons]
    exact ⟨congrArg _ ih1, congrArg _ ih2⟩

def strictZToNatTree : ℕ → List ℤ → Strict (BTree ℕ)
  | 0, [] => .val (.leaf 0)
  | 0, (.ofNat n) :: _ =>
    match forceNat n with | .val n' => .val (.leaf n') | .dummy => .dummy
  | 0, (.negSucc _) :: _ => .dummy
  | d + 1, l =>
    match strictSplitEvenOdd l with
    | .val (ev, od) =>
      match strictZToNatTree d ev, strictZToNatTree d od with
      | .val tl, .val tr => .val (.node tl tr)
      | _, _ => .dummy
    | .dummy => .dummy

private theorem mem_splitEvenOdd {α : Type} : ∀ (l : List α) (x : α),
    (x ∈ (splitEvenOdd l).1 → x ∈ l) ∧ (x ∈ (splitEvenOdd l).2 → x ∈ l)
  | [], _ => by simp [splitEvenOdd]
  | [_], _ => by simp [splitEvenOdd]
  | a :: b :: rest, x => by
    obtain ⟨h1, h2⟩ := mem_splitEvenOdd rest x
    simp only [splitEvenOdd, List.mem_cons]
    exact ⟨fun h => h.elim (fun e => Or.inl e) (fun m => Or.inr (Or.inr (h1 m))),
           fun h => h.elim (fun e => Or.inr (Or.inl e)) (fun m => Or.inr (Or.inr (h2 m)))⟩

private theorem strictZToNatTree_eq : ∀ (d : ℕ) (zs : List ℤ),
    (∀ z ∈ zs, 0 ≤ z) →
    strictZToNatTree d zs = .val (BTree.ofList 0 d (zs.map Int.toNat))
  | 0, [], _ => rfl
  | 0, (.ofNat n) :: _, _ => by simp [strictZToNatTree, forceNat_eq, BTree.ofList]
  | 0, (.negSucc n) :: _, hnn => by
    have := hnn (.negSucc n) (by simp)
    omega
  | d + 1, zs, hnn => by
    simp only [strictZToNatTree, strictSplitEvenOdd_eq, BTree.ofList]
    have h1 : ∀ z ∈ (splitEvenOdd zs).1, 0 ≤ z := fun z hz => hnn z ((mem_splitEvenOdd zs z).1 hz)
    have h2 : ∀ z ∈ (splitEvenOdd zs).2, 0 ≤ z := fun z hz => hnn z ((mem_splitEvenOdd zs z).2 hz)
    rw [strictZToNatTree_eq d _ h1, strictZToNatTree_eq d _ h2]
    have hm := splitEvenOdd_map Int.toNat zs
    rw [← hm.1, ← hm.2]

def strictWMetaList : List WMeta3 → StrictH (List WMeta3)
  | [] => .val []
  | (a, b, c) :: xs =>
    match forceNatH a, forceNatH b, forceNatH c, strictWMetaList xs with
    | .val a', .val b', .val c', .val xs' => .val ((a', b', c') :: xs')
    | _, _, _, _ => .dummy

private theorem strictWMetaList_eq : ∀ xs : List WMeta3, strictWMetaList xs = .val xs
  | [] => rfl
  | (a, b, c) :: xs => by simp [strictWMetaList, forceNatH_eq, strictWMetaList_eq xs]

def checkCodesRow (ct : BTree ℕ) (mi : WMeta3) : List WMeta3 → List ℤ → Bool
  | _, [] => true
  | mL, (.ofNat code) :: ps =>
    let skip := code / 32768
    let bid := code % 16384
    match dropGen skip mL with
    | mj :: mRest =>
      Nat.beq (btreeGetFast ct bid) (mi.1 + mj.1) && checkCodesRow ct mi mRest ps
    | [] => false
  | _, (.negSucc _) :: _ => false

private theorem checkCodesRow_spec (ct : BTree ℕ) (mi : WMeta3) (fullM : List WMeta3) :
    ∀ (cur : ℕ) (pL : List ℤ),
      checkCodesRow ct mi (fullM.drop cur) pL = true →
      ∀ e ∈ decodePlanRow cur pL,
        e.1 < fullM.length ∧
        BTree.get ct e.2.2 = mi.1 + ((fullM[e.1]?).getD (0, 0, 0)).1
  | _, [], _, _, he => by simp [decodePlanRow] at he
  | _, (.negSucc _) :: _, h, _, _ => by simp [checkCodesRow] at h
  | cur, (.ofNat code) :: ps, h, e, he => by
    simp only [checkCodesRow, dropGen_eq, List.drop_drop] at h
    set skip := code / 32768
    set diag := Nat.beq ((code / 16384) % 2) 1
    set bid := code % 16384
    set j := cur + skip
    cases hd : fullM.drop j with
    | nil => rw [hd] at h; simp at h
    | cons mj mRest =>
      rw [hd] at h
      simp only [Bool.and_eq_true, Nat.beq_eq, btreeGetFast_eq] at h
      have hj : j < fullM.length := by
        by_contra hge
        have : fullM.drop j = [] := List.drop_eq_nil_of_le (by omega)
        rw [this] at hd; cases hd
      have hcons := List.drop_eq_getElem_cons hj
      rw [hd] at hcons
      injection hcons with hmj hmRest
      subst hmj; subst hmRest
      simp only [decodePlanRow, List.mem_cons] at he
      rcases he with rfl | hm
      · refine ⟨hj, ?_⟩
        dsimp only [bid, j, skip] at h hj ⊢
        simpa [List.getElem?_eq_getElem hj] using h.1
      · exact checkCodesRow_spec ct mi fullM (j + 1) ps h.2 e hm

def checkCodesAll (ct : BTree ℕ) (allM : List WMeta3) : List WMeta3 → List (Array ℤ) → Bool
  | [], [] => true
  | mi :: mis, r :: rs => checkCodesRow ct mi allM r.toList && checkCodesAll ct allM mis rs
  | _, _ => false

private theorem checkCodesAll_spec (ct : BTree ℕ) (allM : List WMeta3) :
    ∀ (mis : List WMeta3) (rs : List (Array ℤ)),
      checkCodesAll ct allM mis rs = true →
      rs.length = mis.length ∧
      ∀ k < mis.length, ∀ e ∈ decodePlanRow 0 ((rs[k]?).getD #[]).toList,
        e.1 < allM.length ∧
        BTree.get ct e.2.2 = ((mis[k]?).getD (0, 0, 0)).1 + ((allM[e.1]?).getD (0, 0, 0)).1
  | [], [], _ => ⟨rfl, fun _ hk => by simp at hk⟩
  | _ :: _, [], h => by simp [checkCodesAll] at h
  | [], _ :: _, h => by simp [checkCodesAll] at h
  | mi :: mis, r :: rs, h => by
    simp only [checkCodesAll, Bool.and_eq_true] at h
    obtain ⟨hlen, hrest⟩ := checkCodesAll_spec ct allM mis rs h.2
    refine ⟨by simp [hlen], fun k hk e he => ?_⟩
    cases k with
    | zero =>
      have h0 : checkCodesRow ct mi (allM.drop 0) r.toList = true := h.1
      simpa using checkCodesRow_spec ct mi allM 0 r.toList h0 e (by simpa using he)
    | succ k' =>
      simpa using hrest k' (by simpa using hk) e (by simpa using he)

def wMetas3Def : List WMeta3 :=
  Frontier580WordCache.cache.toList.map (fun w => (abelCode w, w.length, FrontierWords.cost w))

def checkShardCodePlan (d nB : ℕ) (codeArr : Array ℤ) (plan : FortyBoxArray.Rows) : Bool :=
  Nat.beq codeArr.toList.length nB &&
  Nat.ble nB (2 ^ d) &&
  incZList codeArr.toList &&
  match strictZToNatTree d codeArr.toList, strictWMetaList wMetas3Def with
  | .val ct, .val ms => checkCodesAll ct ms ms plan.toList
  | _, _ => false

private theorem wMetas3_get (k : N4) :
    (wMetas3Def[k.val]?).getD (0, 0, 0) =
      (abelCode (indexedWord4 k), (indexedWord4 k).length, FrontierWords.cost (indexedWord4 k)) := by
  have hk : k.val < words4.length := by rw [length_words4]; exact k.isLt
  simp [wMetas3Def, Frontier580WordCache.linked, List.getElem?_map, List.getElem?_eq_getElem hk,
    indexedWord4, List.get_eq_getElem]

theorem checkShardCodePlan_spec (d nB : ℕ) (codeArr : Array ℤ) (plan : FortyBoxArray.Rows)
    (hok : checkShardCodePlan d nB codeArr plan = true) :
    let cs := codeArr.toList.map Int.toNat
    cs.length = nB ∧ nB ≤ 2 ^ d ∧ cs.Pairwise (· < ·) ∧ plan.toList.length = 580 ∧
    ∀ (i : N4) (e : DecEntry), e ∈ decodePlanRow 0 ((plan.toList[i.val]?).getD #[]).toList →
      e.2.2 < nB →
      ∃ (hj : e.1 < 580),
        (cs[e.2.2]?).getD 0 = abelCode (indexedWord4 i) + abelCode (indexedWord4 ⟨e.1, hj⟩) := by
  unfold checkShardCodePlan at hok
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hok
  rcases hok with ⟨⟨⟨hlen, hbnd⟩, hinc⟩, hall⟩
  obtain ⟨hnn, hpw⟩ := incZList_spec codeArr.toList hinc
  rw [strictZToNatTree_eq d codeArr.toList hnn, strictWMetaList_eq] at hall
  dsimp only at hall
  have hmLen : wMetas3Def.length = 580 := by
    simp [wMetas3Def, Frontier580WordCache.linked, length_words4]
  obtain ⟨hpLen, hspec⟩ := checkCodesAll_spec (BTree.ofList 0 d (codeArr.toList.map Int.toNat))
    wMetas3Def wMetas3Def plan.toList hall
  refine ⟨by simp [hlen], hbnd, hpw, hpLen.trans hmLen, fun i e he heB => ?_⟩
  obtain ⟨hjM, hcd⟩ := hspec i.val (by omega) e he
  have hj : e.1 < 580 := by omega
  refine ⟨hj, ?_⟩
  rw [BTree.get_ofList 0 d _ e.2.2 (by omega), wMetas3_get i, wMetas3_get ⟨e.1, hj⟩] at hcd
  exact hcd

def checkSupChain (c0 c1 c2 c3 : Array ℤ) : Bool :=
  let l0 := c0.toList.map Int.toNat
  let l1 := c1.toList.map Int.toNat
  let l2 := c2.toList.map Int.toNat
  let l3 := c3.toList.map Int.toNat
  Nat.blt 0 l0.length && Nat.blt 0 l1.length && Nat.blt 0 l2.length && Nat.blt 0 l3.length &&
  Nat.blt (l0.getLastD 0) (l1.headD 0) &&
  Nat.blt (l1.getLastD 0) (l2.headD 0) &&
  Nat.blt (l2.getLastD 0) (l3.headD 0)

private theorem pairwise_le_last : ∀ (xs : List ℕ), xs.Pairwise (· < ·) →
    ∀ x ∈ xs, x ≤ xs.getLastD 0
  | [], _, _, hx => by simp at hx
  | [a], _, x, hx => by simp only [List.mem_singleton] at hx; subst hx; simp [List.getLastD]
  | a :: b :: rest, hpw, x, hx => by
    obtain ⟨ha, hpw'⟩ := List.pairwise_cons.mp hpw
    have ih := pairwise_le_last (b :: rest) hpw'
    have hlast : (a :: b :: rest).getLastD 0 = (b :: rest).getLastD 0 := rfl
    rw [hlast]
    rcases List.mem_cons.mp hx with rfl | hm
    · exact le_trans (le_of_lt (ha b (by simp))) (ih b (by simp))
    · exact ih x hm

private theorem pairwise_head_le : ∀ (xs : List ℕ), xs.Pairwise (· < ·) →
    ∀ x ∈ xs, xs.headD 0 ≤ x
  | [], _, _, hx => by simp at hx
  | a :: rest, hpw, x, hx => by
    obtain ⟨ha, _⟩ := List.pairwise_cons.mp hpw
    simp only [List.headD]
    rcases List.mem_cons.mp hx with rfl | hm
    · exact le_rfl
    · exact le_of_lt (ha x hm)

private theorem getLastD_append_cons (y : ℕ) (ys : List ℕ) : ∀ (a : List ℕ),
    (a ++ y :: ys).getLastD 0 = (y :: ys).getLastD 0
  | [] => rfl
  | x :: xs => by
    have ih := getLastD_append_cons y ys xs
    cases hxy : xs ++ y :: ys with
    | nil =>
      have hl := congrArg List.length hxy
      simp at hl
    | cons z zs =>
      rw [hxy] at ih
      simpa [List.cons_append, hxy, List.getLastD] using ih

private theorem pairwise_chain2 {a b : List ℕ} (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (_ha0 : 0 < a.length) (hb0 : 0 < b.length) (hlt : a.getLastD 0 < b.headD 0) :
    (a ++ b).Pairwise (· < ·) ∧ (a ++ b).getLastD 0 = b.getLastD 0 := by
  refine ⟨List.pairwise_append.mpr ⟨ha, hb, fun x hx y hy => ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (pairwise_le_last a ha x hx) (lt_of_lt_of_le hlt (pairwise_head_le b hb y hy))
  · cases b with
    | nil => simp at hb0
    | cons y ys => exact getLastD_append_cons y ys a

private theorem checkSupChain_nodup {c0 c1 c2 c3 : Array ℤ}
    (hpw0 : (c0.toList.map Int.toNat).Pairwise (· < ·))
    (hpw1 : (c1.toList.map Int.toNat).Pairwise (· < ·))
    (hpw2 : (c2.toList.map Int.toNat).Pairwise (· < ·))
    (hpw3 : (c3.toList.map Int.toNat).Pairwise (· < ·))
    (hch : checkSupChain c0 c1 c2 c3 = true) :
    ((c0.toList.map Int.toNat ++ c1.toList.map Int.toNat ++
      c2.toList.map Int.toNat ++ c3.toList.map Int.toNat).Nodup) := by
  unfold checkSupChain at hch
  simp only [Bool.and_eq_true, Nat.blt_eq] at hch
  rcases hch with ⟨⟨⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩, hc01⟩, hc12⟩, hc23⟩
  set l0 := c0.toList.map Int.toNat
  set l1 := c1.toList.map Int.toNat
  set l2 := c2.toList.map Int.toNat
  set l3 := c3.toList.map Int.toNat
  obtain ⟨hp01, hlast01⟩ := pairwise_chain2 hpw0 hpw1 hl0 hl1 hc01
  have hl01 : 0 < (l0 ++ l1).length := by simp; omega
  rw [← hlast01] at hc12
  obtain ⟨hp012, hlast012⟩ := pairwise_chain2 hp01 hpw2 hl01 hl2 hc12
  have hl012 : 0 < (l0 ++ l1 ++ l2).length := by simp; omega
  rw [← hlast012] at hc23
  obtain ⟨hp0123, _⟩ := pairwise_chain2 hp012 hpw3 hl012 hl3 hc23
  exact hp0123.imp ne_of_lt

/-! #### Row-sliced upper-triangular partition checker (`runPartSlice`) -/

def strictDecList : List DecEntry → StrictH (List DecEntry)
  | [] => .val []
  | (j, dg, b) :: xs =>
    match forceNatH j, strictDecList xs with
    | .val j', .val xs' =>
      if dg then
        match forceNatH b with | .val b' => .val ((j', true, b') :: xs') | .dummy => .dummy
      else
        match forceNatH b with | .val b' => .val ((j', false, b') :: xs') | .dummy => .dummy
    | _, _ => .dummy

private theorem strictDecList_eq : ∀ xs : List DecEntry, strictDecList xs = .val xs
  | [] => rfl
  | (_, true, _) :: xs => by simp [strictDecList, forceNatH_eq, strictDecList_eq xs]
  | (_, false, _) :: xs => by simp [strictDecList, forceNatH_eq, strictDecList_eq xs]

def strictLCList : List LC → StrictH (List LC)
  | [] => .val []
  | (l, c) :: xs =>
    match forceNatH l, forceNatH c, strictLCList xs with
    | .val l', .val c', .val xs' => .val ((l', c') :: xs')
    | _, _, _ => .dummy

private theorem strictLCList_eq : ∀ xs : List LC, strictLCList xs = .val xs
  | [] => rfl
  | (l, c) :: xs => by simp [strictLCList, forceNatH_eq, strictLCList_eq xs]

def popAt (cur : ℕ) : List DecEntry → Option (Bool × ℕ) × List DecEntry
  | [] => (none, [])
  | e :: rest =>
    if Nat.beq e.1 cur then (some e.2, rest)
    else (none, e :: rest)

def checkPartHit (isDiag : Bool) (nB : ℕ) : Option (Bool × ℕ) → Bool
  | none => false
  | some (diag, bid) => Bool.beq diag isDiag && Nat.blt bid nB

private theorem checkPartHit_spec {isDiag : Bool} {nB : ℕ} {dg : Bool} {bid : ℕ}
    (h : checkPartHit isDiag nB (some (dg, bid)) = true) :
    dg = isDiag ∧ bid < nB := by
  cases dg <;> cases isDiag <;> simp [checkPartHit, Bool.beq, Nat.blt_eq] at h ⊢ <;> exact h

def checkUniquePart (isDiag : Bool) (n0 n1 n2 n3 : ℕ)
    (o0 o1 o2 o3 : Option (Bool × ℕ)) : Bool :=
  match o0, o1, o2, o3 with
  | some h0, none, none, none => checkPartHit isDiag n0 (some h0)
  | none, some h1, none, none => checkPartHit isDiag n1 (some h1)
  | none, none, some h2, none => checkPartHit isDiag n2 (some h2)
  | none, none, none, some h3 => checkPartHit isDiag n3 (some h3)
  | _, _, _, _ => false

def verifyPartRowLC (n0 n1 n2 n3 nOut i : ℕ) (mi : LC) :
    ℕ → List LC → List DecEntry → List DecEntry → List DecEntry → List DecEntry → List DecEntry → Bool
  | _, [], d0, d1, d2, d3, d4 =>
    d0.isEmpty && d1.isEmpty && d2.isEmpty && d3.isEmpty && d4.isEmpty
  | cur, mj :: mjs, d0, d1, d2, d3, d4 =>
    let p0 := popAt cur d0
    let p1 := popAt cur d1
    let p2 := popAt cur d2
    let p3 := popAt cur d3
    let p4 := popAt cur d4
    let totLen := mi.1 + mj.1
    let totCost := mi.2 + mj.2
    let isDiag := Nat.beq i cur
    if Nat.ble totLen 4 && Nat.ble totCost 10 then
      p0.1.isNone && p1.1.isNone && p2.1.isNone && p3.1.isNone && p4.1.isNone &&
      verifyPartRowLC n0 n1 n2 n3 nOut i mi (cur + 1) mjs p0.2 p1.2 p2.2 p3.2 p4.2
    else if Nat.ble totCost 10 then
      p0.1.isNone && p1.1.isNone && p2.1.isNone && p3.1.isNone &&
      checkPartHit isDiag nOut p4.1 &&
      verifyPartRowLC n0 n1 n2 n3 nOut i mi (cur + 1) mjs p0.2 p1.2 p2.2 p3.2 p4.2
    else
      p4.1.isNone &&
      checkUniquePart isDiag n0 n1 n2 n3 p0.1 p1.1 p2.1 p3.1 &&
      verifyPartRowLC n0 n1 n2 n3 nOut i mi (cur + 1) mjs p0.2 p1.2 p2.2 p3.2 p4.2

def noLtHead (i : ℕ) : List DecEntry → Bool
  | [] => true
  | (j, _, _) :: _ => Nat.ble i j

def verifyPartSlice (n0 n1 n2 n3 nOut : ℕ) :
    ℕ → ℕ → List LC → List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → List (Array ℤ) → Bool
  | 0, _, _, _, _, _, _, _ => true
  | cnt + 1, i, mi :: mis, r0 :: rs0, r1 :: rs1, r2 :: rs2, r3 :: rs3, r4 :: rs4 =>
    match strictDecList (decodePlanRow 0 r0.toList),
          strictDecList (decodePlanRow 0 r1.toList),
          strictDecList (decodePlanRow 0 r2.toList),
          strictDecList (decodePlanRow 0 r3.toList),
          strictDecList (decodePlanRow 0 r4.toList) with
    | .val d0, .val d1, .val d2, .val d3, .val d4 =>
      noLtHead i d0 && noLtHead i d1 && noLtHead i d2 && noLtHead i d3 && noLtHead i d4 &&
      verifyPartRowLC n0 n1 n2 n3 nOut i mi i (mi :: mis) d0 d1 d2 d3 d4 &&
      verifyPartSlice n0 n1 n2 n3 nOut cnt (i + 1) mis rs0 rs1 rs2 rs3 rs4
    | _, _, _, _, _ => false
  | _ + 1, _, _, _, _, _, _, _ => false

def lcsAllDef : List LC :=
  Frontier580WordCache.cache.toList.map (fun w => (w.length, FrontierWords.cost w))

def runPartSlice (n0 n1 n2 n3 nOut start cnt : ℕ)
    (p0 p1 p2 p3 pOut : FortyBoxArray.Rows) : Bool :=
  match strictLCList (lcsAllDef.drop start) with
  | .val ms =>
    verifyPartSlice n0 n1 n2 n3 nOut cnt start ms
      (p0.toList.drop start) (p1.toList.drop start)
      (p2.toList.drop start) (p3.toList.drop start)
      (pOut.toList.drop start)
  | .dummy => false

private theorem decodePlanRow_ge : ∀ (cur : ℕ) (pL : List ℤ) (e : DecEntry),
    e ∈ decodePlanRow cur pL → cur ≤ e.1
  | _, [], _, h => by simp [decodePlanRow] at h
  | _, (.negSucc _) :: _, _, h => by simp [decodePlanRow] at h
  | cur, (.ofNat code) :: ps, e, h => by
    simp only [decodePlanRow, List.mem_cons] at h
    rcases h with rfl | hm
    · dsimp only; omega
    · have := decodePlanRow_ge (cur + code / 32768 + 1) ps e hm
      omega

private theorem decodePlanRow_pw : ∀ (cur : ℕ) (pL : List ℤ),
    (decodePlanRow cur pL).Pairwise (fun a b => a.1 < b.1)
  | _, [] => List.Pairwise.nil
  | _, (.negSucc _) :: _ => List.Pairwise.nil
  | cur, (.ofNat code) :: ps => by
    simp only [decodePlanRow]
    refine List.pairwise_cons.mpr ⟨fun e he => ?_, decodePlanRow_pw _ ps⟩
    have := decodePlanRow_ge (cur + code / 32768 + 1) ps e he
    dsimp only; omega

def DecInv (cur : ℕ) (d : List DecEntry) : Prop :=
  d.Pairwise (fun a b => a.1 < b.1) ∧ ∀ e ∈ d, cur ≤ e.1

private theorem decInv_of_noLtHead (i : ℕ) (pL : List ℤ) (h : noLtHead i (decodePlanRow 0 pL) = true) :
    DecInv i (decodePlanRow 0 pL) := by
  have hpw := decodePlanRow_pw 0 pL
  refine ⟨hpw, fun e he => ?_⟩
  cases hd : decodePlanRow 0 pL with
  | nil => rw [hd] at he; simp at he
  | cons a rest =>
    rw [hd] at hpw he h
    simp only [noLtHead, Nat.ble_eq] at h
    obtain ⟨ha, _⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp he with rfl | hm
    · exact h
    · have := ha e hm; omega

private theorem popAt_none {cur : ℕ} {d : List DecEntry} (hinv : DecInv cur d)
    (hn : (popAt cur d).1 = none) :
    (popAt cur d).2 = d ∧ DecInv (cur + 1) d ∧ ∀ e ∈ d, e.1 ≠ cur := by
  cases d with
  | nil => exact ⟨rfl, ⟨List.Pairwise.nil, fun _ h => by simp at h⟩, fun _ h => by simp at h⟩
  | cons a rest =>
    rcases a with ⟨j, dg, b⟩
    simp only [popAt] at hn ⊢
    by_cases hj : Nat.beq j cur = true
    · rw [hj] at hn; simp at hn
    · have hjf : Nat.beq j cur = false := Bool.eq_false_iff.mpr hj
      have hjne : j ≠ cur := by simpa [Nat.beq_eq] using hj
      rw [hjf]
      have hjge : cur ≤ j := hinv.2 (j, dg, b) (by simp)
      obtain ⟨ha, _⟩ := List.pairwise_cons.mp hinv.1
      refine ⟨rfl, ⟨hinv.1, fun e he => ?_⟩, fun e he => ?_⟩
      · rcases List.mem_cons.mp he with rfl | hm
        · dsimp only; omega
        · have := ha e hm; omega
      · rcases List.mem_cons.mp he with rfl | hm
        · exact hjne
        · have := ha e hm; omega

private theorem popAt_some {cur : ℕ} {d : List DecEntry} {dg : Bool} {b : ℕ}
    (hinv : DecInv cur d) (hs : (popAt cur d).1 = some (dg, b)) :
    d = (cur, dg, b) :: (popAt cur d).2 ∧ DecInv (cur + 1) (popAt cur d).2 := by
  cases d with
  | nil => simp [popAt] at hs
  | cons a rest =>
    rcases a with ⟨j, dg0, b0⟩
    simp only [popAt] at hs ⊢
    by_cases hj : Nat.beq j cur = true
    · rw [hj] at hs ⊢
      have hje : j = cur := Nat.beq_eq.mp hj
      subst hje
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩
      obtain ⟨ha, hpw'⟩ := List.pairwise_cons.mp hinv.1
      refine ⟨rfl, ⟨hpw', fun e he => ?_⟩⟩
      have := ha e he; dsimp only at this; omega
    · have hjf : Nat.beq j cur = false := Bool.eq_false_iff.mpr hj
      rw [hjf] at hs; simp at hs

def selDec (s : ℕ) (d0 d1 d2 d3 d4 : List DecEntry) : List DecEntry :=
  match s with
  | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | _ => d4

def selN (s n0 n1 n2 n3 nOut : ℕ) : ℕ :=
  match s with
  | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | _ => nOut

private theorem verifyPartRowLC_spec (n0 n1 n2 n3 nOut i : ℕ) (mi : LC) :
    ∀ (cur : ℕ) (mjs : List LC) (d0 d1 d2 d3 d4 : List DecEntry),
      DecInv cur d0 → DecInv cur d1 → DecInv cur d2 → DecInv cur d3 → DecInv cur d4 →
      verifyPartRowLC n0 n1 n2 n3 nOut i mi cur mjs d0 d1 d2 d3 d4 = true →
      (∀ s < 5, ∀ e ∈ selDec s d0 d1 d2 d3 d4,
        cur ≤ e.1 ∧ e.1 < cur + mjs.length ∧ e.2.1 = decide (i = e.1) ∧ e.2.2 < selN s n0 n1 n2 n3 nOut) ∧
      (∀ k < mjs.length,
        let j := cur + k
        let mj := (mjs[k]?).getD (0, 0)
        if mi.1 + mj.1 ≤ 4 ∧ mi.2 + mj.2 ≤ 10 then
          ∀ s < 5, ∀ e ∈ selDec s d0 d1 d2 d3 d4, e.1 ≠ j
        else if mi.2 + mj.2 ≤ 10 then
          (∀ s < 4, ∀ e ∈ selDec s d0 d1 d2 d3 d4, e.1 ≠ j) ∧
          ∃ bid < nOut, (j, decide (i = j), bid) ∈ d4
        else
          (∀ e ∈ d4, e.1 ≠ j) ∧
          ∃ s_hit < 4, ∃ bid < selN s_hit n0 n1 n2 n3 nOut,
            (j, decide (i = j), bid) ∈ selDec s_hit d0 d1 d2 d3 d4 ∧
            ∀ s < 4, s ≠ s_hit → ∀ e ∈ selDec s d0 d1 d2 d3 d4, e.1 ≠ j)
  | cur, [], d0, d1, d2, d3, d4, _, _, _, _, _, hv => by
    simp only [verifyPartRowLC, Bool.and_eq_true, List.isEmpty_iff] at hv
    rcases hv with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨fun s hs e he => ?_, fun k hk => by simp at hk⟩
    interval_cases s <;> simp [selDec] at he
  | cur, mj :: mjs, d0, d1, d2, d3, d4, hi0, hi1, hi2, hi3, hi4, hv => by
    simp only [verifyPartRowLC] at hv
    set p0 := popAt cur d0
    set p1 := popAt cur d1
    set p2 := popAt cur d2
    set p3 := popAt cur d3
    set p4 := popAt cur d4
    have hDiagEq : Nat.beq i cur = decide (i = cur) := by
      by_cases hic : i = cur
      · subst hic; simp
      · have hbf : Nat.beq i cur = false := Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using hic)
        rw [hbf, decide_eq_false hic]
    have hisN {α : Type} {o : Option α} (ho : o.isNone = true) : o = none := Option.isNone_iff_eq_none.mp ho
    by_cases hin : mi.1 + mj.1 ≤ 4 ∧ mi.2 + mj.2 ≤ 10
    · have hcond : (Nat.ble (mi.1 + mj.1) 4 && Nat.ble (mi.2 + mj.2) 10) = true := by
        simp [Nat.ble_eq, hin]
      simp only [hcond, ite_true, Bool.and_eq_true] at hv
      rcases hv with ⟨⟨⟨⟨⟨ho0, ho1⟩, ho2⟩, ho3⟩, ho4⟩, hrest⟩
      obtain ⟨he0, inv0', hn0⟩ := popAt_none hi0 (hisN ho0)
      obtain ⟨he1, inv1', hn1⟩ := popAt_none hi1 (hisN ho1)
      obtain ⟨he2, inv2', hn2⟩ := popAt_none hi2 (hisN ho2)
      obtain ⟨he3, inv3', hn3⟩ := popAt_none hi3 (hisN ho3)
      obtain ⟨he4, inv4', hn4⟩ := popAt_none hi4 (hisN ho4)
      rw [he0, he1, he2, he3, he4] at hrest
      obtain ⟨ihB, ihC⟩ := verifyPartRowLC_spec n0 n1 n2 n3 nOut i mi (cur + 1) mjs d0 d1 d2 d3 d4
        inv0' inv1' inv2' inv3' inv4' hrest
      refine ⟨fun s hs e he => ?_, fun k hk => ?_⟩
      · obtain ⟨hc1, hlt, hd, hb⟩ := ihB s hs e he
        exact ⟨by omega, by simp; omega, hd, hb⟩
      · cases k with
        | zero =>
          simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some, hin, and_self, ite_true]
          intro s hs; interval_cases s
          · exact hn0
          · exact hn1
          · exact hn2
          · exact hn3
          · exact hn4
        | succ k' =>
          have ihk := ihC k' (by simpa using hk)
          rw [show cur + 1 + k' = cur + (k' + 1) by omega] at ihk
          simpa using ihk
    · have hcondF : (Nat.ble (mi.1 + mj.1) 4 && Nat.ble (mi.2 + mj.2) 10) = false :=
        Bool.eq_false_iff.mpr (fun h => by simp only [Bool.and_eq_true, Nat.ble_eq] at h; exact hin h)
      simp only [hcondF, Bool.false_eq_true, ite_false] at hv
      by_cases hcost : mi.2 + mj.2 ≤ 10
      · have hcB : Nat.ble (mi.2 + mj.2) 10 = true := Nat.ble_eq.mpr hcost
        simp only [hcB, ite_true, Bool.and_eq_true] at hv
        rcases hv with ⟨⟨⟨⟨⟨ho0, ho1⟩, ho2⟩, ho3⟩, hhit4⟩, hrest⟩
        obtain ⟨he0, inv0', hn0⟩ := popAt_none hi0 (hisN ho0)
        obtain ⟨he1, inv1', hn1⟩ := popAt_none hi1 (hisN ho1)
        obtain ⟨he2, inv2', hn2⟩ := popAt_none hi2 (hisN ho2)
        obtain ⟨he3, inv3', hn3⟩ := popAt_none hi3 (hisN ho3)
        cases ho4 : p4.1 with
        | none => rw [ho4] at hhit4; simp [checkPartHit] at hhit4
        | some db4 =>
          rcases db4 with ⟨dg4, bid4⟩
          rw [ho4] at hhit4
          have hhit4' := checkPartHit_spec hhit4
          rw [hDiagEq] at hhit4'
          obtain ⟨he4, inv4'⟩ := popAt_some hi4 ho4
          rw [he0, he1, he2, he3] at hrest
          obtain ⟨ihB, ihC⟩ := verifyPartRowLC_spec n0 n1 n2 n3 nOut i mi (cur + 1) mjs d0 d1 d2 d3 p4.2
            inv0' inv1' inv2' inv3' inv4' hrest
          refine ⟨fun s hs e he => ?_, fun k hk => ?_⟩
          · by_cases hs4 : s < 4
            · have hsd : selDec s d0 d1 d2 d3 d4 = selDec s d0 d1 d2 d3 p4.2 := by interval_cases s <;> rfl
              rw [hsd] at he
              obtain ⟨hc1, hlt, hd, hb⟩ := ihB s hs e he
              exact ⟨by omega, by simp; omega, hd, hb⟩
            · have hsEq : s = 4 := by omega
              subst hsEq
              simp only [selDec, selN] at he ⊢
              rw [he4] at he
              rcases List.mem_cons.mp he with rfl | hm
              · exact ⟨le_rfl, by simp, hhit4'.1, hhit4'.2⟩
              · obtain ⟨hc1, hlt, hd, hb⟩ := ihB 4 (by omega) e hm
                exact ⟨by omega, by simp; omega, hd, hb⟩
          · cases k with
            | zero =>
              dsimp only
              simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some]
              rw [if_neg hin, if_pos hcost]
              refine ⟨fun s hs => ?_, ⟨bid4, hhit4'.2, ?_⟩⟩
              · interval_cases s
                · exact hn0
                · exact hn1
                · exact hn2
                · exact hn3
              · rw [he4, ← hhit4'.1]; simp
            | succ k' =>
              have ihk := ihC k' (by simpa using hk)
              rw [show cur + 1 + k' = cur + (k' + 1) by omega] at ihk
              simp only [List.getElem?_cons_succ]
              by_cases h1 : mi.1 + ((mjs[k']?).getD (0, 0)).1 ≤ 4 ∧ mi.2 + ((mjs[k']?).getD (0, 0)).2 ≤ 10
              · simp only [h1, and_self, ite_true] at ihk ⊢
                intro s hs e he
                by_cases hs4 : s < 4
                · have hsd : selDec s d0 d1 d2 d3 d4 = selDec s d0 d1 d2 d3 p4.2 := by interval_cases s <;> rfl
                  rw [hsd] at he; exact ihk s hs e he
                · have hsEq : s = 4 := by omega
                  subst hsEq; simp only [selDec] at he
                  rw [he4] at he
                  rcases List.mem_cons.mp he with rfl | hm
                  · dsimp only; omega
                  · exact ihk 4 (by omega) e hm
              · simp only [h1, ite_false] at ihk ⊢
                by_cases h2 : mi.2 + ((mjs[k']?).getD (0, 0)).2 ≤ 10
                · simp only [h2, ite_true] at ihk ⊢
                  refine ⟨fun s hs e he => ?_, ?_⟩
                  · have hsd : selDec s d0 d1 d2 d3 d4 = selDec s d0 d1 d2 d3 p4.2 := by interval_cases s <;> rfl
                    rw [hsd] at he; exact ihk.1 s hs e he
                  · obtain ⟨b', hb', hm'⟩ := ihk.2
                    exact ⟨b', hb', by rw [he4]; exact List.mem_cons_of_mem _ hm'⟩
                · simp only [h2, ite_false] at ihk ⊢
                  refine ⟨fun e he => ?_, ?_⟩
                  · rw [he4] at he
                    rcases List.mem_cons.mp he with rfl | hm
                    · dsimp only; omega
                    · exact ihk.1 e hm
                  · obtain ⟨sh, hsh, b', hb', hm', hoth⟩ := ihk.2
                    refine ⟨sh, hsh, b', hb', ?_, fun s hs hne e he => ?_⟩
                    · have hsd : selDec sh d0 d1 d2 d3 d4 = selDec sh d0 d1 d2 d3 p4.2 := by interval_cases sh <;> rfl
                      rw [hsd]; exact hm'
                    · have hsd : selDec s d0 d1 d2 d3 d4 = selDec s d0 d1 d2 d3 p4.2 := by interval_cases s <;> rfl
                      rw [hsd] at he; exact hoth s hs hne e he
      · have hcBF : Nat.ble (mi.2 + mj.2) 10 = false :=
          Bool.eq_false_iff.mpr (by simpa [Nat.ble_eq] using hcost)
        simp only [hcBF, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hv
        rcases hv with ⟨⟨ho4, huniq⟩, hrest⟩
        obtain ⟨he4, inv4', hn4⟩ := popAt_none hi4 (hisN ho4)
        rw [he4] at hrest
        have finishSup (sh : ℕ) (hsh : sh < 4) (dgS : Bool) (bidS : ℕ)
            (hhit : checkPartHit (Nat.beq i cur) (selN sh n0 n1 n2 n3 nOut) (some (dgS, bidS)) = true)
            (inv0' : DecInv (cur + 1) p0.2) (inv1' : DecInv (cur + 1) p1.2)
            (inv2' : DecInv (cur + 1) p2.2) (inv3' : DecInv (cur + 1) p3.2)
            (hhead : selDec sh d0 d1 d2 d3 d4 = (cur, dgS, bidS) :: selDec sh p0.2 p1.2 p2.2 p3.2 d4)
            (hother : ∀ s < 4, s ≠ sh → selDec s p0.2 p1.2 p2.2 p3.2 d4 = selDec s d0 d1 d2 d3 d4 ∧
              ∀ e ∈ selDec s d0 d1 d2 d3 d4, e.1 ≠ cur) :
            (∀ s < 5, ∀ e ∈ selDec s d0 d1 d2 d3 d4,
              cur ≤ e.1 ∧ e.1 < cur + (mj :: mjs).length ∧ e.2.1 = decide (i = e.1) ∧ e.2.2 < selN s n0 n1 n2 n3 nOut) ∧
            (∀ k < (mj :: mjs).length,
              let j := cur + k
              let mj' := ((mj :: mjs)[k]?).getD (0, 0)
              if mi.1 + mj'.1 ≤ 4 ∧ mi.2 + mj'.2 ≤ 10 then
                ∀ s < 5, ∀ e ∈ selDec s d0 d1 d2 d3 d4, e.1 ≠ j
              else if mi.2 + mj'.2 ≤ 10 then
                (∀ s < 4, ∀ e ∈ selDec s d0 d1 d2 d3 d4, e.1 ≠ j) ∧
                ∃ bid < nOut, (j, decide (i = j), bid) ∈ d4
              else
                (∀ e ∈ d4, e.1 ≠ j) ∧
                ∃ s_hit < 4, ∃ bid < selN s_hit n0 n1 n2 n3 nOut,
                  (j, decide (i = j), bid) ∈ selDec s_hit d0 d1 d2 d3 d4 ∧
                  ∀ s < 4, s ≠ s_hit → ∀ e ∈ selDec s d0 d1 d2 d3 d4, e.1 ≠ j) := by
          have hhit' := checkPartHit_spec hhit
          rw [hDiagEq] at hhit'
          obtain ⟨ihB, ihC⟩ := verifyPartRowLC_spec n0 n1 n2 n3 nOut i mi (cur + 1) mjs p0.2 p1.2 p2.2 p3.2 d4
            inv0' inv1' inv2' inv3' inv4' hrest
          refine ⟨fun s hs e he => ?_, fun k hk => ?_⟩
          · by_cases hs4 : s < 4
            · by_cases hss : s = sh
              · subst hss; rw [hhead] at he
                rcases List.mem_cons.mp he with rfl | hm
                · exact ⟨le_rfl, by simp, hhit'.1, hhit'.2⟩
                · obtain ⟨hc1, hlt, hd, hb⟩ := ihB s hs e hm
                  exact ⟨by omega, by simp; omega, hd, hb⟩
              · rw [← (hother s hs4 hss).1] at he
                obtain ⟨hc1, hlt, hd, hb⟩ := ihB s hs e he
                exact ⟨by omega, by simp; omega, hd, hb⟩
            · have hsEq : s = 4 := by omega
              subst hsEq
              obtain ⟨hc1, hlt, hd, hb⟩ := ihB 4 (by omega) e he
              exact ⟨by omega, by simp; omega, hd, hb⟩
          · cases k with
            | zero =>
              dsimp only
              simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some]
              rw [if_neg hin, if_neg hcost]
              refine ⟨hn4, ⟨sh, hsh, bidS, hhit'.2, ?_, fun s hs hne => (hother s hs hne).2⟩⟩
              rw [hhead, ← hhit'.1]; simp
            | succ k' =>
              have ihk := ihC k' (by simpa using hk)
              rw [show cur + 1 + k' = cur + (k' + 1) by omega] at ihk
              have hmemImp : ∀ s < 5, ∀ e ∈ selDec s d0 d1 d2 d3 d4, e.1 = cur + (k' + 1) →
                  e ∈ selDec s p0.2 p1.2 p2.2 p3.2 d4 := by
                intro s hs e he heq
                by_cases hs4 : s < 4
                · by_cases hss : s = sh
                  · subst hss; rw [hhead] at he
                    rcases List.mem_cons.mp he with rfl | hm
                    · dsimp only at heq; omega
                    · exact hm
                  · rwa [(hother s hs4 hss).1]
                · have hsEq : s = 4 := by omega
                  subst hsEq; exact he
              have hmemRev : ∀ s < 4, ∀ e ∈ selDec s p0.2 p1.2 p2.2 p3.2 d4,
                  e ∈ selDec s d0 d1 d2 d3 d4 := by
                intro s hs e he
                by_cases hss : s = sh
                · subst hss; rw [hhead]; exact List.mem_cons_of_mem _ he
                · rwa [← (hother s hs hss).1]
              simp only [List.getElem?_cons_succ]
              by_cases h1 : mi.1 + ((mjs[k']?).getD (0, 0)).1 ≤ 4 ∧ mi.2 + ((mjs[k']?).getD (0, 0)).2 ≤ 10
              · simp only [h1, and_self, ite_true] at ihk ⊢
                exact fun s hs e he heq => ihk s hs e (hmemImp s hs e he heq) heq
              · simp only [h1, ite_false] at ihk ⊢
                by_cases h2 : mi.2 + ((mjs[k']?).getD (0, 0)).2 ≤ 10
                · simp only [h2, ite_true] at ihk ⊢
                  exact ⟨fun s hs e he heq => ihk.1 s hs e (hmemImp s (by omega) e he heq) heq, ihk.2⟩
                · simp only [h2, ite_false] at ihk ⊢
                  refine ⟨ihk.1, ?_⟩
                  obtain ⟨sh', hsh', b', hb', hm', hoth⟩ := ihk.2
                  refine ⟨sh', hsh', b', hb', hmemRev sh' hsh' _ hm', fun s hs hne e he heq => ?_⟩
                  exact hoth s hs hne e (hmemImp s (by omega) e he heq) heq
        cases ho0 : p0.1 with
        | none =>
          obtain ⟨he0, inv0', hn0⟩ := popAt_none hi0 ho0
          cases ho1 : p1.1 with
          | none =>
            obtain ⟨he1, inv1', hn1⟩ := popAt_none hi1 ho1
            cases ho2 : p2.1 with
            | none =>
              obtain ⟨he2, inv2', hn2⟩ := popAt_none hi2 ho2
              cases ho3 : p3.1 with
              | none => rw [ho0, ho1, ho2, ho3] at huniq; simp [checkUniquePart] at huniq
              | some db3 =>
                rcases db3 with ⟨dg3, bid3⟩
                rw [ho0, ho1, ho2, ho3] at huniq
                obtain ⟨he3, inv3'⟩ := popAt_some hi3 ho3
                exact finishSup 3 (by omega) dg3 bid3 huniq (he0.symm ▸ inv0') (he1.symm ▸ inv1') (he2.symm ▸ inv2') inv3' he3
                  (fun s hs hne => by interval_cases s <;> first | exact absurd rfl hne | exact ⟨he0, hn0⟩ | exact ⟨he1, hn1⟩ | exact ⟨he2, hn2⟩)
            | some db2 =>
              cases ho3 : p3.1 with
              | some _ => rw [ho0, ho1, ho2, ho3] at huniq; simp [checkUniquePart] at huniq
              | none =>
                rcases db2 with ⟨dg2, bid2⟩
                rw [ho0, ho1, ho2, ho3] at huniq
                obtain ⟨he2, inv2'⟩ := popAt_some hi2 ho2
                obtain ⟨he3, inv3', hn3⟩ := popAt_none hi3 ho3
                exact finishSup 2 (by omega) dg2 bid2 huniq (he0.symm ▸ inv0') (he1.symm ▸ inv1') inv2' (he3.symm ▸ inv3') he2
                  (fun s hs hne => by interval_cases s <;> first | exact absurd rfl hne | exact ⟨he0, hn0⟩ | exact ⟨he1, hn1⟩ | exact ⟨he3, hn3⟩)
          | some db1 =>
            cases ho2 : p2.1 with
            | some _ => rw [ho0, ho1, ho2] at huniq; cases p3.1 <;> simp [checkUniquePart] at huniq
            | none =>
              cases ho3 : p3.1 with
              | some _ => rw [ho0, ho1, ho2, ho3] at huniq; simp [checkUniquePart] at huniq
              | none =>
                rcases db1 with ⟨dg1, bid1⟩
                rw [ho0, ho1, ho2, ho3] at huniq
                obtain ⟨he1, inv1'⟩ := popAt_some hi1 ho1
                obtain ⟨he2, inv2', hn2⟩ := popAt_none hi2 ho2
                obtain ⟨he3, inv3', hn3⟩ := popAt_none hi3 ho3
                exact finishSup 1 (by omega) dg1 bid1 huniq (he0.symm ▸ inv0') inv1' (he2.symm ▸ inv2') (he3.symm ▸ inv3') he1
                  (fun s hs hne => by interval_cases s <;> first | exact absurd rfl hne | exact ⟨he0, hn0⟩ | exact ⟨he2, hn2⟩ | exact ⟨he3, hn3⟩)
        | some db0 =>
          cases ho1 : p1.1 with
          | some _ => rw [ho0, ho1] at huniq; cases p2.1 <;> cases p3.1 <;> simp [checkUniquePart] at huniq
          | none =>
            cases ho2 : p2.1 with
            | some _ => rw [ho0, ho1, ho2] at huniq; cases p3.1 <;> simp [checkUniquePart] at huniq
            | none =>
              cases ho3 : p3.1 with
              | some _ => rw [ho0, ho1, ho2, ho3] at huniq; simp [checkUniquePart] at huniq
              | none =>
                rcases db0 with ⟨dg0, bid0⟩
                rw [ho0, ho1, ho2, ho3] at huniq
                obtain ⟨he0, inv0'⟩ := popAt_some hi0 ho0
                obtain ⟨he1, inv1', hn1⟩ := popAt_none hi1 ho1
                obtain ⟨he2, inv2', hn2⟩ := popAt_none hi2 ho2
                obtain ⟨he3, inv3', hn3⟩ := popAt_none hi3 ho3
                exact finishSup 0 (by omega) dg0 bid0 huniq inv0' (he1.symm ▸ inv1') (he2.symm ▸ inv2') (he3.symm ▸ inv3') he0
                  (fun s hs hne => by interval_cases s <;> first | exact absurd rfl hne | exact ⟨he1, hn1⟩ | exact ⟨he2, hn2⟩ | exact ⟨he3, hn3⟩)

def RowPartOK (n0 n1 n2 n3 nOut : ℕ) (p0 p1 p2 p3 pOut : FortyBoxArray.Rows) (i : ℕ) : Prop :=
  let d0 := decodePlanRow 0 ((p0.toList[i]?).getD #[]).toList
  let d1 := decodePlanRow 0 ((p1.toList[i]?).getD #[]).toList
  let d2 := decodePlanRow 0 ((p2.toList[i]?).getD #[]).toList
  let d3 := decodePlanRow 0 ((p3.toList[i]?).getD #[]).toList
  let d4 := decodePlanRow 0 ((pOut.toList[i]?).getD #[]).toList
  let mjs := lcsAllDef.drop i
  let mi := (lcsAllDef[i]?).getD (0, 0)
  (∀ s < 5, DecInv i (selDec s d0 d1 d2 d3 d4)) ∧
  (∀ s < 5, ∀ e ∈ selDec s d0 d1 d2 d3 d4,
    i ≤ e.1 ∧ e.1 < 580 ∧ e.2.1 = decide (i = e.1) ∧ e.2.2 < selN s n0 n1 n2 n3 nOut) ∧
  (∀ k < mjs.length,
    let j := i + k
    let mj := (mjs[k]?).getD (0, 0)
    if mi.1 + mj.1 ≤ 4 ∧ mi.2 + mj.2 ≤ 10 then
      ∀ s < 5, ∀ e ∈ selDec s d0 d1 d2 d3 d4, e.1 ≠ j
    else if mi.2 + mj.2 ≤ 10 then
      (∀ s < 4, ∀ e ∈ selDec s d0 d1 d2 d3 d4, e.1 ≠ j) ∧
      ∃ bid < nOut, (j, decide (i = j), bid) ∈ d4
    else
      (∀ e ∈ d4, e.1 ≠ j) ∧
      ∃ s_hit < 4, ∃ bid < selN s_hit n0 n1 n2 n3 nOut,
        (j, decide (i = j), bid) ∈ selDec s_hit d0 d1 d2 d3 d4 ∧
        ∀ s < 4, s ≠ s_hit → ∀ e ∈ selDec s d0 d1 d2 d3 d4, e.1 ≠ j)

private theorem verifyPartSlice_spec (n0 n1 n2 n3 nOut : ℕ) (p0 p1 p2 p3 pOut : FortyBoxArray.Rows) :
    ∀ (cnt start : ℕ),
      start + cnt ≤ 580 →
      verifyPartSlice n0 n1 n2 n3 nOut cnt start (lcsAllDef.drop start)
        (p0.toList.drop start) (p1.toList.drop start)
        (p2.toList.drop start) (p3.toList.drop start)
        (pOut.toList.drop start) = true →
      ∀ k < cnt, RowPartOK n0 n1 n2 n3 nOut p0 p1 p2 p3 pOut (start + k)
  | 0, _, _, _, k, hk => by simp at hk
  | cnt + 1, start, hle, hv, k, hk => by
    have hLcLen : lcsAllDef.length = 580 := by
      simp [lcsAllDef, Frontier580WordCache.linked, length_words4]
    have hst : start < lcsAllDef.length := by omega
    rw [List.drop_eq_getElem_cons hst] at hv
    cases hd0 : p0.toList.drop start with
    | nil => rw [hd0] at hv; simp [verifyPartSlice] at hv
    | cons r0 rs0 =>
    cases hd1 : p1.toList.drop start with
    | nil => rw [hd1] at hv; simp [verifyPartSlice] at hv
    | cons r1 rs1 =>
    cases hd2 : p2.toList.drop start with
    | nil => rw [hd2] at hv; simp [verifyPartSlice] at hv
    | cons r2 rs2 =>
    cases hd3 : p3.toList.drop start with
    | nil => rw [hd3] at hv; simp [verifyPartSlice] at hv
    | cons r3 rs3 =>
    cases hd4 : pOut.toList.drop start with
    | nil => rw [hd4] at hv; simp [verifyPartSlice] at hv
    | cons r4 rs4 =>
      rw [hd0, hd1, hd2, hd3, hd4] at hv
      unfold verifyPartSlice at hv
      rw [strictDecList_eq, strictDecList_eq, strictDecList_eq, strictDecList_eq, strictDecList_eq] at hv
      dsimp only at hv
      simp only [Bool.and_eq_true] at hv
      rcases hv with ⟨⟨⟨⟨⟨⟨hn0, hn1⟩, hn2⟩, hn3⟩, hn4⟩, hrow⟩, htail⟩
      have dropHeadEq {p : FortyBoxArray.Rows} {r : Array ℤ} {rs : List (Array ℤ)}
          (hdp : p.toList.drop start = r :: rs) :
          (p.toList[start]?).getD #[] = r ∧ rs = p.toList.drop (start + 1) := by
        have hsLt : start < p.toList.length := by
          by_contra hge
          have : p.toList.drop start = [] := List.drop_eq_nil_of_le (by omega)
          rw [this] at hdp; cases hdp
        have hc := List.drop_eq_getElem_cons hsLt
        rw [hdp] at hc
        injection hc with h1 h2
        exact ⟨by simp [List.getElem?_eq_getElem hsLt, h1], h2⟩
      obtain ⟨hg0, hrs0⟩ := dropHeadEq hd0
      obtain ⟨hg1, hrs1⟩ := dropHeadEq hd1
      obtain ⟨hg2, hrs2⟩ := dropHeadEq hd2
      obtain ⟨hg3, hrs3⟩ := dropHeadEq hd3
      obtain ⟨hg4, hrs4⟩ := dropHeadEq hd4
      cases k with
      | zero =>
        simp only [Nat.add_zero]
        unfold RowPartOK
        rw [hg0, hg1, hg2, hg3, hg4, List.getElem?_eq_getElem hst, Option.getD_some]
        have inv0 := decInv_of_noLtHead start r0.toList hn0
        have inv1 := decInv_of_noLtHead start r1.toList hn1
        have inv2 := decInv_of_noLtHead start r2.toList hn2
        have inv3 := decInv_of_noLtHead start r3.toList hn3
        have inv4 := decInv_of_noLtHead start r4.toList hn4
        have hmjsEq : lcsAllDef[start] :: lcsAllDef.drop (start + 1) = lcsAllDef.drop start :=
          (List.drop_eq_getElem_cons hst).symm
        obtain ⟨hB, hC⟩ := verifyPartRowLC_spec n0 n1 n2 n3 nOut start lcsAllDef[start] start
          (lcsAllDef[start] :: lcsAllDef.drop (start + 1))
          (decodePlanRow 0 r0.toList) (decodePlanRow 0 r1.toList)
          (decodePlanRow 0 r2.toList) (decodePlanRow 0 r3.toList)
          (decodePlanRow 0 r4.toList) inv0 inv1 inv2 inv3 inv4 hrow
        rw [hmjsEq] at hB hC
        have hlen580 : start + (lcsAllDef.drop start).length = 580 := by
          rw [List.length_drop, hLcLen]; omega
        rw [hlen580] at hB
        refine ⟨fun s hs => by interval_cases s <;> assumption, hB, hC⟩
      | succ k' =>
        rw [hrs0, hrs1, hrs2, hrs3, hrs4] at htail
        have ih := verifyPartSlice_spec n0 n1 n2 n3 nOut p0 p1 p2 p3 pOut cnt (start + 1) (by omega) htail k' (by omega)
        rwa [show start + 1 + k' = start + (k' + 1) by omega] at ih

theorem runPartSlice_ok {n0 n1 n2 n3 nOut start cnt : ℕ} {p0 p1 p2 p3 pOut : FortyBoxArray.Rows}
    (hle : start + cnt ≤ 580)
    (hok : runPartSlice n0 n1 n2 n3 nOut start cnt p0 p1 p2 p3 pOut = true) :
    ∀ k < cnt, RowPartOK n0 n1 n2 n3 nOut p0 p1 p2 p3 pOut (start + k) := by
  unfold runPartSlice at hok
  rw [strictLCList_eq] at hok
  exact verifyPartSlice_spec n0 n1 n2 n3 nOut p0 p1 p2 p3 pOut cnt start hle hok

/-! #### Structural `DecEntry` sum bridge and master `sup` / `out` theorems -/

private theorem decList_sum_eq_finset (i : ℕ) (val : ℕ → ℤ) (bid : ℕ) :
    ∀ (d : List DecEntry),
      d.Pairwise (fun a b => a.1 < b.1) →
      (∀ e ∈ d, e.1 < 580 ∧ e.2.1 = decide (i = e.1)) →
      ((d.map (fun e =>
        if e.2.2 = bid then
          let v := val e.1
          if e.2.1 then v else v + v
        else 0)).sum) =
      ∑ j : N4,
        if ∃ e ∈ d, e.1 = j.val ∧ e.2.2 = bid then
          let v := val j.val
          if i = j.val then v else v + v
        else 0
  | [], _, _ => by simp
  | (j₀, dg₀, b₀) :: rest, hpw, hbnd => by
    obtain ⟨ha, hpw'⟩ := List.pairwise_cons.mp hpw
    have hb0 := hbnd (j₀, dg₀, b₀) (by simp)
    have hrestB : ∀ e ∈ rest, e.1 < 580 ∧ e.2.1 = decide (i = e.1) :=
      fun e he => hbnd e (List.mem_cons_of_mem _ he)
    have ih := decList_sum_eq_finset i val bid rest hpw' hrestB
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    let jFin : N4 := ⟨j₀, hb0.1⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jFin),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ jFin)]
    have hnoRest : ∀ e ∈ rest, e.1 ≠ j₀ := fun e he => by have := ha e he; dsimp only at this; omega
    have hheadEq :
        (if b₀ = bid then (if dg₀ then val j₀ else val j₀ + val j₀) else 0) +
        (if ∃ e ∈ rest, e.1 = jFin.val ∧ e.2.2 = bid then
          (if i = jFin.val then val jFin.val else val jFin.val + val jFin.val) else 0) =
        (if ∃ e ∈ (j₀, dg₀, b₀) :: rest, e.1 = jFin.val ∧ e.2.2 = bid then
          (if i = jFin.val then val jFin.val else val jFin.val + val jFin.val) else 0) := by
      have hfRest : ¬(∃ e ∈ rest, e.1 = j₀ ∧ e.2.2 = bid) := fun ⟨e, he, heq, _⟩ => hnoRest e he heq
      have hiff0 : (∃ e ∈ (j₀, dg₀, b₀) :: rest, e.1 = j₀ ∧ e.2.2 = bid) ↔ b₀ = bid := by
        constructor
        · rintro ⟨e, he, heq, hb⟩
          rcases List.mem_cons.mp he with rfl | hm
          · exact hb
          · exact False.elim (hnoRest e hm heq)
        · intro hb; exact ⟨(j₀, dg₀, b₀), by simp, rfl, hb⟩
      have hdg : dg₀ = decide (i = j₀) := hb0.2
      change _ + (if ∃ e ∈ rest, e.1 = j₀ ∧ e.2.2 = bid then
          (if i = j₀ then val j₀ else val j₀ + val j₀) else 0) =
        (if ∃ e ∈ (j₀, dg₀, b₀) :: rest, e.1 = j₀ ∧ e.2.2 = bid then
          (if i = j₀ then val j₀ else val j₀ + val j₀) else 0)
      rw [if_neg hfRest, add_zero]
      by_cases hb : b₀ = bid
      · rw [if_pos hb, if_pos (hiff0.mpr hb), hdg]
        by_cases hij : i = j₀ <;> simp [hij]
      · rw [if_neg hb, if_neg (mt hiff0.mp hb)]
    have htailEq :
        (∑ x ∈ Finset.univ.erase jFin,
          if ∃ e ∈ rest, e.1 = x.val ∧ e.2.2 = bid then
            (if i = x.val then val x.val else val x.val + val x.val) else 0) =
        (∑ x ∈ Finset.univ.erase jFin,
          if ∃ e ∈ (j₀, dg₀, b₀) :: rest, e.1 = x.val ∧ e.2.2 = bid then
            (if i = x.val then val x.val else val x.val + val x.val) else 0) := by
      apply Finset.sum_congr rfl; intro x hx
      have hne : x.val ≠ j₀ := fun heq => (Finset.mem_erase.mp hx).1 (Fin.ext heq)
      have hiffX : (∃ e ∈ (j₀, dg₀, b₀) :: rest, e.1 = x.val ∧ e.2.2 = bid) ↔
          (∃ e ∈ rest, e.1 = x.val ∧ e.2.2 = bid) := by
        constructor
        · rintro ⟨e, he, heq, hb⟩
          rcases List.mem_cons.mp he with rfl | hm
          · exact False.elim (hne heq.symm)
          · exact ⟨e, hm, heq, hb⟩
        · rintro ⟨e, hm, heq, hb⟩
          exact ⟨e, List.mem_cons_of_mem _ hm, heq, hb⟩
      simp only [hiffX]
    rw [← add_assoc, hheadEq, htailEq]

private theorem lcsAll_get (k : N4) :
    (lcsAllDef[k.val]?).getD (0, 0) = ((indexedWord4 k).length, FrontierWords.cost (indexedWord4 k)) := by
  have hk : k.val < words4.length := by rw [length_words4]; exact k.isLt
  simp [lcsAllDef, Frontier580WordCache.linked, List.getElem?_map, List.getElem?_eq_getElem hk,
    indexedWord4, List.get_eq_getElem]

def selPlan (s : ℕ) (p0 p1 p2 p3 pOut : FortyBoxArray.Rows) : FortyBoxArray.Rows :=
  match s with
  | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | _ => pOut

def selCodeArr (s : ℕ) (c0 c1 c2 c3 cOut : Array ℤ) : Array ℤ :=
  match s with
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | _ => cOut

def selDepth (s d0 d1 d2 d3 dOut : ℕ) : ℕ :=
  match s with
  | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | _ => dOut

private theorem supCodes_inj {c0 c1 c2 c3 : Array ℤ}
    (hnd : (c0.toList.map Int.toNat ++ c1.toList.map Int.toNat ++
            c2.toList.map Int.toNat ++ c3.toList.map Int.toNat).Nodup)
    {s₁ s₂ b₁ b₂ : ℕ} (hs₁ : s₁ < 4) (hs₂ : s₂ < 4)
    (hb₁ : b₁ < ((selCodeArr s₁ c0 c1 c2 c3 #[]).toList.map Int.toNat).length)
    (hb₂ : b₂ < ((selCodeArr s₂ c0 c1 c2 c3 #[]).toList.map Int.toNat).length)
    (heq : (((selCodeArr s₁ c0 c1 c2 c3 #[]).toList.map Int.toNat)[b₁]?).getD 0 =
           (((selCodeArr s₂ c0 c1 c2 c3 #[]).toList.map Int.toNat)[b₂]?).getD 0) :
    s₁ = s₂ ∧ b₁ = b₂ := by
  set l0 := c0.toList.map Int.toNat
  set l1 := c1.toList.map Int.toNat
  set l2 := c2.toList.map Int.toNat
  set l3 := c3.toList.map Int.toNat
  set allL := l0 ++ l1 ++ l2 ++ l3
  let gIdx (s b : ℕ) : ℕ :=
    match s with
    | 0 => b
    | 1 => l0.length + b
    | 2 => l0.length + l1.length + b
    | _ => l0.length + l1.length + l2.length + b
  have hgGet : ∀ s < 4, ∀ b (hb : b < ((selCodeArr s c0 c1 c2 c3 #[]).toList.map Int.toNat).length),
      gIdx s b < allL.length ∧
      (allL[gIdx s b]?).getD 0 = (((selCodeArr s c0 c1 c2 c3 #[]).toList.map Int.toNat)[b]?).getD 0 := by
    intro s hs b hb
    have hlAll : allL.length = l0.length + l1.length + l2.length + l3.length := by
      simp [allL, List.length_append, Nat.add_assoc]
    have hl01 : (l0 ++ l1).length = l0.length + l1.length := List.length_append
    have hl012 : (l0 ++ l1 ++ l2).length = l0.length + l1.length + l2.length := by
      simp [List.length_append, Nat.add_assoc]
    interval_cases s
    · change b < l0.length at hb
      simp only [selCodeArr, gIdx]
      have hlt : b < allL.length := by omega
      refine ⟨hlt, ?_⟩
      rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hb]
      simp only [Option.getD_some, allL]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left hb]
    · change b < l1.length at hb
      simp only [selCodeArr, gIdx]
      have hlt : l0.length + b < allL.length := by omega
      refine ⟨hlt, ?_⟩
      rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hb]
      simp only [Option.getD_some, allL]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
    · change b < l2.length at hb
      simp only [selCodeArr, gIdx]
      have hlt : l0.length + l1.length + b < allL.length := by omega
      refine ⟨hlt, ?_⟩
      rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hb]
      simp only [Option.getD_some, allL]
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hsub : l0.length + l1.length + b - (l0 ++ l1).length = b := by omega
      simp only [hsub]
    · change b < l3.length at hb
      simp only [selCodeArr, gIdx]
      have hlt : l0.length + l1.length + l2.length + b < allL.length := by omega
      refine ⟨hlt, ?_⟩
      rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hb]
      simp only [Option.getD_some, allL]
      rw [List.getElem_append_right (by omega)]
      have hsub : l0.length + l1.length + l2.length + b - (l0 ++ l1 ++ l2).length = b := by omega
      simp only [hsub]
  obtain ⟨hg1, hv1⟩ := hgGet s₁ hs₁ b₁ hb₁
  obtain ⟨hg2, hv2⟩ := hgGet s₂ hs₂ b₂ hb₂
  have hallEq : allL[gIdx s₁ b₁]'hg1 = allL[gIdx s₂ b₂]'hg2 := by
    rw [List.getElem?_eq_getElem hg1] at hv1
    rw [List.getElem?_eq_getElem hg2] at hv2
    exact (hv1.trans heq).trans hv2.symm
  have hidxEq : gIdx s₁ b₁ = gIdx s₂ b₂ := (List.Nodup.getElem_inj_iff hnd).mp hallEq
  have hl0E : (c0.toList.map Int.toNat).length = l0.length := rfl
  have hl1E : (c1.toList.map Int.toNat).length = l1.length := rfl
  have hl2E : (c2.toList.map Int.toNat).length = l2.length := rfl
  have hl3E : (c3.toList.map Int.toNat).length = l3.length := rfl
  interval_cases s₁ <;> interval_cases s₂ <;>
    simp only [selCodeArr, gIdx, hl0E, hl1E, hl2E, hl3E] at hb₁ hb₂ hidxEq <;> omega

private theorem classSum_rat_eq {tab : FortyBoxArray.Rows} {D : ℤ} (u : RawWord) :
    classSum (toReal (rationalTable (FortyBoxArray.read tab : Matrix N4 N4 ℤ) D)) u =
      ((∑ i : N4, ∑ j : N4, if prodKey i j = u then (FortyBoxArray.read tab : Matrix N4 N4 ℤ) i j else 0 : ℤ) : ℝ) / (D : ℝ) := by
  unfold classSum
  rw [Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl; intro i _
  rw [Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl; intro j _
  split_ifs
  · simp [toReal, rationalTable]
  · simp

theorem sup_of_delta_checks
    {d0 d1 d2 d3 n0 n1 n2 n3 nOut : ℕ}
    {c0 c1 c2 c3 : Array ℤ}
    {p0 p1 p2 p3 pOut tab : FortyBoxArray.Rows} {D : ℤ}
    (hsym : checkSym580 tab = true)
    (hc0 : checkShardCodePlan d0 n0 c0 p0 = true)
    (hc1 : checkShardCodePlan d1 n1 c1 p1 = true)
    (hc2 : checkShardCodePlan d2 n2 c2 p2 = true)
    (hc3 : checkShardCodePlan d3 n3 c3 p3 = true)
    (hchain : checkSupChain c0 c1 c2 c3 = true)
    (hpart : ∀ i < 580, RowPartOK n0 n1 n2 n3 nOut p0 p1 p2 p3 pOut i)
    (hz0 : checkDeltaZero d0 tab p0 = true)
    (hz1 : checkDeltaZero d1 tab p1 = true)
    (hz2 : checkDeltaZero d2 tab p2 = true)
    (hz3 : checkDeltaZero d3 tab p3 = true) :
    ∀ u : RawWord, 10 < FrontierWords.cost u →
      classSum (toReal (rationalTable (FortyBoxArray.read tab : Matrix N4 N4 ℤ) D)) u = 0 := by
  obtain ⟨_, _, hWsym⟩ := sym_of_check580 tab hsym
  obtain ⟨hl0, hb0, hpw0, hp0L, hsp0⟩ := checkShardCodePlan_spec d0 n0 c0 p0 hc0
  obtain ⟨hl1, hb1, hpw1, hp1L, hsp1⟩ := checkShardCodePlan_spec d1 n1 c1 p1 hc1
  obtain ⟨hl2, hb2, hpw2, hp2L, hsp2⟩ := checkShardCodePlan_spec d2 n2 c2 p2 hc2
  obtain ⟨hl3, hb3, hpw3, hp3L, hsp3⟩ := checkShardCodePlan_spec d3 n3 c3 p3 hc3
  have hnd := checkSupChain_nodup hpw0 hpw1 hpw2 hpw3 hchain
  have hLcLen : lcsAllDef.length = 580 := by
    simp [lcsAllDef, Frontier580WordCache.linked, length_words4]
  intro u hcost
  rw [classSum_rat_eq]
  by_cases hex : ∃ a b : N4, prodKey a b = u
  · obtain ⟨a₀, b₀, rfl⟩ := hex
    -- Normalize to upper-triangular pair (i₀ ≤ j₀)
    have hexU : ∃ i₀ j₀ : N4, i₀.val ≤ j₀.val ∧ prodKey i₀ j₀ = prodKey a₀ b₀ := by
      by_cases hab : a₀.val ≤ b₀.val
      · exact ⟨a₀, b₀, hab, rfl⟩
      · exact ⟨b₀, a₀, by omega, prodKey_comm b₀ a₀⟩
    obtain ⟨i₀, j₀, hij₀, hpk₀⟩ := hexU
    rw [← hpk₀] at hcost ⊢
    set u₀ := prodKey i₀ j₀
    set q := abelCode u₀
    -- Locate unique (s₀, bid₀) for (i₀, j₀) from RowPartOK at i₀
    obtain ⟨_, hB₀, hC₀⟩ := hpart i₀.val i₀.isLt
    have hk₀ : j₀.val - i₀.val < (lcsAllDef.drop i₀.val).length := by
      rw [List.length_drop, hLcLen]; omega
    have hc₀ := hC₀ (j₀.val - i₀.val) hk₀
    dsimp only at hc₀
    have hjEq₀ : i₀.val + (j₀.val - i₀.val) = j₀.val := by omega
    have hmjEq₀ : ((lcsAllDef.drop i₀.val)[j₀.val - i₀.val]?).getD (0, 0) = (lcsAllDef[j₀.val]?).getD (0, 0) := by
      rw [List.getElem?_drop, hjEq₀]
    rw [hjEq₀, hmjEq₀, lcsAll_get i₀, lcsAll_get j₀] at hc₀
    have hcostSum₀ : 10 < FrontierWords.cost (indexedWord4 i₀) + FrontierWords.cost (indexedWord4 j₀) := by
      rwa [← prodKey_cost]
    have hnIn₀ : ¬((indexedWord4 i₀).length + (indexedWord4 j₀).length ≤ 4 ∧
        FrontierWords.cost (indexedWord4 i₀) + FrontierWords.cost (indexedWord4 j₀) ≤ 10) := by omega
    have hnLe₀ : ¬(FrontierWords.cost (indexedWord4 i₀) + FrontierWords.cost (indexedWord4 j₀) ≤ 10) := by omega
    rw [if_neg hnIn₀, if_neg hnLe₀] at hc₀
    obtain ⟨_, s₀, hs₀, bid₀, hbid₀, hmem₀, _⟩ := hc₀
    -- Extract code specification for s₀
    have hspS : ∀ s < 4,
        let cs := (selCodeArr s c0 c1 c2 c3 #[]).toList.map Int.toNat
        let pl := selPlan s p0 p1 p2 p3 pOut
        let dp := selDepth s d0 d1 d2 d3 0
        cs.length = selN s n0 n1 n2 n3 nOut ∧
        selN s n0 n1 n2 n3 nOut ≤ 2 ^ dp ∧
        pl.toList.length = 580 ∧
        checkDeltaZero dp tab pl = true ∧
        (∀ (i : N4) (e : DecEntry), e ∈ decodePlanRow 0 ((pl.toList[i.val]?).getD #[]).toList →
          e.2.2 < selN s n0 n1 n2 n3 nOut →
          ∃ (hj : e.1 < 580),
            (cs[e.2.2]?).getD 0 = abelCode (indexedWord4 i) + abelCode (indexedWord4 ⟨e.1, hj⟩)) := by
      intro s hs; interval_cases s
      · exact ⟨hl0, hb0, hp0L, hz0, hsp0⟩
      · exact ⟨hl1, hb1, hp1L, hz1, hsp1⟩
      · exact ⟨hl2, hb2, hp2L, hz2, hsp2⟩
      · exact ⟨hl3, hb3, hp3L, hz3, hsp3⟩
    obtain ⟨hlS₀, hbS₀, hpLS₀, hzS₀, hcdS₀⟩ := hspS s₀ hs₀
    have hmemPl₀ : (j₀.val, decide (i₀.val = j₀.val), bid₀) ∈
        decodePlanRow 0 (((selPlan s₀ p0 p1 p2 p3 pOut).toList[i₀.val]?).getD #[]).toList := by
      interval_cases s₀ <;> exact hmem₀
    obtain ⟨_, hqEq⟩ := hcdS₀ i₀ _ hmemPl₀ hbid₀
    have hqVal : (((selCodeArr s₀ c0 c1 c2 c3 #[]).toList.map Int.toNat)[bid₀]?).getD 0 = q := by
      rw [hqEq]; dsimp only [q, u₀]; rw [abelCode_prodKey]
    -- Apply checkDeltaZero_spec to s₀ and bid₀
    have hbndS₀ : ∀ i < (selPlan s₀ p0 p1 p2 p3 pOut).toList.length,
        ∀ e ∈ decodePlanRow 0 (((selPlan s₀ p0 p1 p2 p3 pOut).toList[i]?).getD #[]).toList,
          e.2.2 < 2 ^ selDepth s₀ d0 d1 d2 d3 0 := by
      intro i hi e he
      rw [hpLS₀] at hi
      obtain ⟨_, hBi, _⟩ := hpart i hi
      have heSel : e ∈ selDec s₀
          (decodePlanRow 0 ((p0.toList[i]?).getD #[]).toList)
          (decodePlanRow 0 ((p1.toList[i]?).getD #[]).toList)
          (decodePlanRow 0 ((p2.toList[i]?).getD #[]).toList)
          (decodePlanRow 0 ((p3.toList[i]?).getD #[]).toList)
          (decodePlanRow 0 ((pOut.toList[i]?).getD #[]).toList) := by
        interval_cases s₀ <;> exact he
      have hltN := (hBi s₀ (by omega) e heSel).2.2.2
      omega
    have hzSum := checkDeltaZero_spec (selDepth s₀ d0 d1 d2 d3 0) tab (selPlan s₀ p0 p1 p2 p3 pOut)
      hzS₀ hbndS₀ bid₀ (by omega)
    rw [hpLS₀, list_range_sum 580] at hzSum
    -- IdentifyhzSum with sym_prodKey_sum!
    have hMatEq : (∑ i : N4, ∑ j : N4, if prodKey i j = u₀ then (FortyBoxArray.read tab : Matrix N4 N4 ℤ) i j else 0) = 0 := by
      rw [sym_prodKey_sum _ hWsym u₀]
      refine Eq.trans ?_ hzSum
      apply Finset.sum_congr rfl; intro i _
      obtain ⟨hInv_i, hB_i, hC_i⟩ := hpart i.val i.isLt
      set d_s := decodePlanRow 0 (((selPlan s₀ p0 p1 p2 p3 pOut).toList[i.val]?).getD #[]).toList
      have hd_eq : d_s = selDec s₀
          (decodePlanRow 0 ((p0.toList[i.val]?).getD #[]).toList)
          (decodePlanRow 0 ((p1.toList[i.val]?).getD #[]).toList)
          (decodePlanRow 0 ((p2.toList[i.val]?).getD #[]).toList)
          (decodePlanRow 0 ((p3.toList[i.val]?).getD #[]).toList)
          (decodePlanRow 0 ((pOut.toList[i.val]?).getD #[]).toList) := by
        dsimp only [d_s]; interval_cases s₀ <;> rfl
      have hpw_ds : d_s.Pairwise (fun a b => a.1 < b.1) := by rw [hd_eq]; exact (hInv_i s₀ (by omega)).1
      have hbnd_ds : ∀ e ∈ d_s, e.1 < 580 ∧ e.2.1 = decide (i.val = e.1) := by
        intro e he; rw [hd_eq] at he
        have hb := hB_i s₀ (by omega) e he
        exact ⟨hb.2.1, hb.2.2.1⟩
      rw [decList_sum_eq_finset i.val (fun j => (((tab.toList[i.val]?).getD #[]).toList[j]?).getD 0) bid₀ d_s hpw_ds hbnd_ds]
      apply Finset.sum_congr rfl; intro j _
      have hiff : (i.val ≤ j.val ∧ prodKey i j = u₀) ↔ (∃ e ∈ d_s, e.1 = j.val ∧ e.2.2 = bid₀) := by
        constructor
        · rintro ⟨hij, hpij⟩
          have hk : j.val - i.val < (lcsAllDef.drop i.val).length := by
            rw [List.length_drop, hLcLen]; omega
          have hcj := hC_i (j.val - i.val) hk
          dsimp only at hcj
          have hjEq : i.val + (j.val - i.val) = j.val := by omega
          have hmjEq : ((lcsAllDef.drop i.val)[j.val - i.val]?).getD (0, 0) = (lcsAllDef[j.val]?).getD (0, 0) := by
            rw [List.getElem?_drop, hjEq]
          rw [hjEq, hmjEq, lcsAll_get i, lcsAll_get j] at hcj
          have hc10 : 10 < FrontierWords.cost (indexedWord4 i) + FrontierWords.cost (indexedWord4 j) := by
            rwa [← prodKey_cost, hpij]
          have hn1 : ¬((indexedWord4 i).length + (indexedWord4 j).length ≤ 4 ∧
              FrontierWords.cost (indexedWord4 i) + FrontierWords.cost (indexedWord4 j) ≤ 10) := by omega
          have hn2 : ¬(FrontierWords.cost (indexedWord4 i) + FrontierWords.cost (indexedWord4 j) ≤ 10) := by omega
          rw [if_neg hn1, if_neg hn2] at hcj
          obtain ⟨_, sh, hsh, b', hb', hm', _⟩ := hcj
          obtain ⟨_, _, _, _, hcdSh⟩ := hspS sh hsh
          have hmPl : (j.val, decide (i.val = j.val), b') ∈
              decodePlanRow 0 (((selPlan sh p0 p1 p2 p3 pOut).toList[i.val]?).getD #[]).toList := by
            interval_cases sh <;> exact hm'
          obtain ⟨_, hcdEq⟩ := hcdSh i _ hmPl hb'
          have hcdQ : (((selCodeArr sh c0 c1 c2 c3 #[]).toList.map Int.toNat)[b']?).getD 0 = q := by
            rw [hcdEq, ← abelCode_prodKey, hpij]
          obtain ⟨hshEq, hbEq⟩ := supCodes_inj hnd hsh hs₀
            (by rw [(hspS sh hsh).1]; exact hb')
            (by rw [hlS₀]; exact hbid₀)
            (hcdQ.trans hqVal.symm)
          rw [hshEq, hbEq] at hmPl
          exact ⟨(j.val, decide (i.val = j.val), bid₀), hmPl, rfl, rfl⟩
        · rintro ⟨e, he, he1, he2⟩
          have heSel : e ∈ selDec s₀
              (decodePlanRow 0 ((p0.toList[i.val]?).getD #[]).toList)
              (decodePlanRow 0 ((p1.toList[i.val]?).getD #[]).toList)
              (decodePlanRow 0 ((p2.toList[i.val]?).getD #[]).toList)
              (decodePlanRow 0 ((p3.toList[i.val]?).getD #[]).toList)
              (decodePlanRow 0 ((pOut.toList[i.val]?).getD #[]).toList) := by
            rw [← hd_eq]; exact he
          have hb := hB_i s₀ (by omega) e heSel
          obtain ⟨hj', hcdEq⟩ := hcdS₀ i e he hb.2.2.2
          have hjFin : (⟨e.1, hj'⟩ : N4) = j := Fin.ext he1
          rw [hjFin, he2, hqVal] at hcdEq
          refine ⟨by omega, ?_⟩
          rw [prodKey_eq_iff_abelCode, abelCode_prodKey]
          exact hcdEq.symm
      dsimp only
      simp only [hiff, read_eq_row_colH]
    simp [hMatEq]
  · have hex' : ∀ i j : N4, prodKey i j ≠ u := fun i j h => hex ⟨i, j, h⟩
    have hz : (∑ i : N4, ∑ j : N4, if prodKey i j = u then (FortyBoxArray.read tab : Matrix N4 N4 ℤ) i j else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      simp [hex' i j]
    simp [hz]

theorem out_of_delta_checks
    {dOut n0 n1 n2 n3 nOut : ℕ}
    {cOut outVec : Array ℤ}
    {p0 p1 p2 p3 pOut tabWR tabWS : FortyBoxArray.Rows} {D : ℤ}
    (hsymR : checkSym580 tabWR = true)
    (hsymS : checkSym580 tabWS = true)
    (hcOut : checkShardCodePlan dOut nOut cOut pOut = true)
    (hvLen : outVec.toList.length = nOut)
    (hpart : ∀ i < 580, RowPartOK n0 n1 n2 n3 nOut p0 p1 p2 p3 pOut i)
    (hmR : checkDeltaMatch dOut tabWR pOut outVec = true)
    (hmS : checkDeltaMatch dOut tabWS pOut outVec = true) :
    ∀ u : RawWord, FrontierWords.cost u ≤ 10 → 5 ≤ u.length →
      classSum (toReal (rationalTable (FortyBoxArray.read tabWR : Matrix N4 N4 ℤ) D)) u =
      classSum (toReal (rationalTable (FortyBoxArray.read tabWS : Matrix N4 N4 ℤ) D)) u := by
  obtain ⟨_, _, hWRsym⟩ := sym_of_check580 tabWR hsymR
  obtain ⟨_, _, hWSsym⟩ := sym_of_check580 tabWS hsymS
  obtain ⟨hlO, hbO, hpwO, hpOL, hspO⟩ := checkShardCodePlan_spec dOut nOut cOut pOut hcOut
  have hndO : (cOut.toList.map Int.toNat).Nodup := hpwO.imp ne_of_lt
  have hLcLen : lcsAllDef.length = 580 := by
    simp [lcsAllDef, Frontier580WordCache.linked, length_words4]
  intro u hcost hlen
  rw [classSum_rat_eq, classSum_rat_eq]
  by_cases hex : ∃ a b : N4, prodKey a b = u
  · obtain ⟨a₀, b₀, rfl⟩ := hex
    have hexU : ∃ i₀ j₀ : N4, i₀.val ≤ j₀.val ∧ prodKey i₀ j₀ = prodKey a₀ b₀ := by
      by_cases hab : a₀.val ≤ b₀.val
      · exact ⟨a₀, b₀, hab, rfl⟩
      · exact ⟨b₀, a₀, by omega, prodKey_comm b₀ a₀⟩
    obtain ⟨i₀, j₀, hij₀, hpk₀⟩ := hexU
    rw [← hpk₀] at hcost hlen ⊢
    set u₀ := prodKey i₀ j₀
    set q := abelCode u₀
    obtain ⟨_, hB₀, hC₀⟩ := hpart i₀.val i₀.isLt
    have hk₀ : j₀.val - i₀.val < (lcsAllDef.drop i₀.val).length := by
      rw [List.length_drop, hLcLen]; omega
    have hc₀ := hC₀ (j₀.val - i₀.val) hk₀
    dsimp only at hc₀
    have hjEq₀ : i₀.val + (j₀.val - i₀.val) = j₀.val := by omega
    have hmjEq₀ : ((lcsAllDef.drop i₀.val)[j₀.val - i₀.val]?).getD (0, 0) = (lcsAllDef[j₀.val]?).getD (0, 0) := by
      rw [List.getElem?_drop, hjEq₀]
    rw [hjEq₀, hmjEq₀, lcsAll_get i₀, lcsAll_get j₀] at hc₀
    have hcostSum₀ : FrontierWords.cost (indexedWord4 i₀) + FrontierWords.cost (indexedWord4 j₀) ≤ 10 := by
      rwa [← prodKey_cost]
    have hlenSum₀ : 5 ≤ (indexedWord4 i₀).length + (indexedWord4 j₀).length := by
      rwa [← prodKey_length]
    have hnIn₀ : ¬((indexedWord4 i₀).length + (indexedWord4 j₀).length ≤ 4 ∧
        FrontierWords.cost (indexedWord4 i₀) + FrontierWords.cost (indexedWord4 j₀) ≤ 10) := by omega
    rw [if_neg hnIn₀, if_pos hcostSum₀] at hc₀
    obtain ⟨_, bid₀, hbid₀, hmem₀⟩ := hc₀
    obtain ⟨_, hqEq⟩ := hspO i₀ _ hmem₀ hbid₀
    have hqVal : ((cOut.toList.map Int.toNat)[bid₀]?).getD 0 = q := by
      rw [hqEq]; dsimp only [q, u₀]; rw [abelCode_prodKey]
    have hbndO : ∀ i < pOut.toList.length,
        ∀ e ∈ decodePlanRow 0 ((pOut.toList[i]?).getD #[]).toList, e.2.2 < 2 ^ dOut := by
      intro i hi e he
      rw [hpOL] at hi
      obtain ⟨_, hBi, _⟩ := hpart i hi
      have hltN := (hBi 4 (by omega) e he).2.2.2
      simp only [selN] at hltN
      omega
    -- Prove matrix sum equals (outVec.toList[bid₀]?).getD 0 for both tabWR and tabWS
    have evalTab (tab : FortyBoxArray.Rows)
        (hWsym : (FortyBoxArray.read tab : Matrix N4 N4 ℤ).transpose = FortyBoxArray.read tab)
        (hm : checkDeltaMatch dOut tab pOut outVec = true) :
        (∑ i : N4, ∑ j : N4, if prodKey i j = u₀ then (FortyBoxArray.read tab : Matrix N4 N4 ℤ) i j else 0) =
        (outVec.toList[bid₀]?).getD 0 := by
      have hmSum := checkDeltaMatch_spec dOut tab pOut outVec hm hbndO bid₀ (by omega) (by omega)
      rw [hpOL, list_range_sum 580] at hmSum
      rw [sym_prodKey_sum _ hWsym u₀, ← hmSum]
      apply Finset.sum_congr rfl; intro i _
      obtain ⟨hInv_i, hB_i, hC_i⟩ := hpart i.val i.isLt
      set d4 := decodePlanRow 0 ((pOut.toList[i.val]?).getD #[]).toList
      have hpw_d4 : d4.Pairwise (fun a b => a.1 < b.1) := (hInv_i 4 (by omega)).1
      have hbnd_d4 : ∀ e ∈ d4, e.1 < 580 ∧ e.2.1 = decide (i.val = e.1) := by
        intro e he
        have hb := hB_i 4 (by omega) e he
        exact ⟨hb.2.1, hb.2.2.1⟩
      rw [decList_sum_eq_finset i.val (fun j => (((tab.toList[i.val]?).getD #[]).toList[j]?).getD 0) bid₀ d4 hpw_d4 hbnd_d4]
      apply Finset.sum_congr rfl; intro j _
      have hiff : (i.val ≤ j.val ∧ prodKey i j = u₀) ↔ (∃ e ∈ d4, e.1 = j.val ∧ e.2.2 = bid₀) := by
        constructor
        · rintro ⟨hij, hpij⟩
          have hk : j.val - i.val < (lcsAllDef.drop i.val).length := by
            rw [List.length_drop, hLcLen]; omega
          have hcj := hC_i (j.val - i.val) hk
          dsimp only at hcj
          have hjEq : i.val + (j.val - i.val) = j.val := by omega
          have hmjEq : ((lcsAllDef.drop i.val)[j.val - i.val]?).getD (0, 0) = (lcsAllDef[j.val]?).getD (0, 0) := by
            rw [List.getElem?_drop, hjEq]
          rw [hjEq, hmjEq, lcsAll_get i, lcsAll_get j] at hcj
          have hcLe : FrontierWords.cost (indexedWord4 i) + FrontierWords.cost (indexedWord4 j) ≤ 10 := by
            rwa [← prodKey_cost, hpij]
          have hlGe : 5 ≤ (indexedWord4 i).length + (indexedWord4 j).length := by
            rwa [← prodKey_length, hpij]
          have hn1 : ¬((indexedWord4 i).length + (indexedWord4 j).length ≤ 4 ∧
              FrontierWords.cost (indexedWord4 i) + FrontierWords.cost (indexedWord4 j) ≤ 10) := by omega
          rw [if_neg hn1, if_pos hcLe] at hcj
          obtain ⟨_, b', hb', hm'⟩ := hcj
          obtain ⟨_, hcdEq⟩ := hspO i _ hm' hb'
          have hcdQ : ((cOut.toList.map Int.toNat)[b']?).getD 0 = q := by
            rw [hcdEq, ← abelCode_prodKey, hpij]
          have hb'Lt : b' < (cOut.toList.map Int.toNat).length := by omega
          have hb0Lt : bid₀ < (cOut.toList.map Int.toNat).length := by omega
          have hbEq : b' = bid₀ := by
            apply (List.Nodup.getElem_inj_iff hndO (i := b') (j := bid₀) (hi := hb'Lt) (hj := hb0Lt)).mp
            rw [List.getElem?_eq_getElem hb'Lt] at hcdQ
            rw [List.getElem?_eq_getElem hb0Lt] at hqVal
            exact hcdQ.trans hqVal.symm
          rw [hbEq] at hm'
          exact ⟨(j.val, decide (i.val = j.val), bid₀), hm', rfl, rfl⟩
        · rintro ⟨e, he, he1, he2⟩
          have hb := hB_i 4 (by omega) e he
          obtain ⟨hj', hcdEq⟩ := hspO i e he hb.2.2.2
          have hjFin : (⟨e.1, hj'⟩ : N4) = j := Fin.ext he1
          rw [hjFin, he2, hqVal] at hcdEq
          refine ⟨by omega, ?_⟩
          rw [prodKey_eq_iff_abelCode, abelCode_prodKey]
          exact hcdEq.symm
      dsimp only
      simp only [hiff, read_eq_row_colH]
    rw [evalTab tabWR hWRsym hmR, evalTab tabWS hWSsym hmS]
  · have hex' : ∀ i j : N4, prodKey i j ≠ u := fun i j h => hex ⟨i, j, h⟩
    have hzR : (∑ i : N4, ∑ j : N4, if prodKey i j = u then (FortyBoxArray.read tabWR : Matrix N4 N4 ℤ) i j else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      simp [hex' i j]
    have hzS : (∑ i : N4, ∑ j : N4, if prodKey i j = u then (FortyBoxArray.read tabWS : Matrix N4 N4 ℤ) i j else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      simp [hex' i j]
    rw [hzR, hzS]

/-! ### 4. Fast `Strict` radix-tree `LfwdS` checker (`lfwdS_eq_of_check`) -/

def accumInDegRow (cacheT : BTree RawWord) (lutT : BTree ℕ) (wi : RawWord × ℕ × ℕ) :
    List (RawWord × ℕ × ℕ) → List ℤ → BTree ℤ → Option (BTree ℤ)
  | [], _, t => some t
  | wj :: wjs, v :: vs, t =>
    if decide (wi.2.1 + wj.2.1 ≤ 4 ∧ wi.2.2 + wj.2.2 ≤ 10) then
      match scatterWord cacheT lutT (wi.1 ++ wj.1) v t with
      | some t' => accumInDegRow cacheT lutT wi wjs vs t'
      | none => none
    else accumInDegRow cacheT lutT wi wjs vs t
  | _ :: _, [], _ => none

def accumInDegAll (cacheT : BTree RawWord) (lutT : BTree ℕ) (allWords : List (RawWord × ℕ × ℕ)) :
    List (RawWord × ℕ × ℕ) → List (List ℤ) → BTree ℤ → Option (BTree ℤ)
  | [], _, t => some t
  | wi :: wis, r :: rs, t =>
    match accumInDegRow cacheT lutT wi allWords r t with
    | some t' => accumInDegAll cacheT lutT allWords wis rs t'
    | none => none
  | _ :: _, [], _ => none

private theorem accumInDegRow_spec {lutT : BTree ℕ} (wi : RawWord × ℕ × ℕ) :
    ∀ (wjs : List (RawWord × ℕ × ℕ)) (vs : List ℤ) (t t' : BTree ℤ),
      BTree.WF 11 t →
      accumInDegRow (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT wi wjs vs t = some t' →
      vs.length = wjs.length →
      BTree.WF 11 t' ∧
      ∀ k : N4, BTree.get t' k.val = BTree.get t k.val +
        ((List.range wjs.length).map (fun j =>
          let wj := (wjs[j]?).getD ([], 0, 0)
          if (wi.2.1 + wj.2.1 ≤ 4 ∧ wi.2.2 + wj.2.2 ≤ 10) ∧ index4 (wi.1 ++ wj.1) = k then
            (vs[j]?).getD 0 else 0)).sum
  | [], _, t, t', hwf, hs, _ => by
    simp only [accumInDegRow, Option.some.injEq] at hs
    subst hs
    exact ⟨hwf, fun _ => by simp⟩
  | _ :: _, [], _, _, _, hs, _ => by simp [accumInDegRow] at hs
  | wj :: wjs, v :: vs, t, t', hwf, hs, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    unfold accumInDegRow at hs
    by_cases hin : wi.2.1 + wj.2.1 ≤ 4 ∧ wi.2.2 + wj.2.2 ≤ 10
    · simp only [hin, decide_true, ite_true] at hs
      cases hsc : scatterWord (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT (wi.1 ++ wj.1) v t with
      | none => simp [hsc] at hs
      | some tMid =>
        rw [hsc] at hs
        try dsimp only at hs
        obtain ⟨hwfMid, hgetMid⟩ := scatterWord_spec hwf hsc
        obtain ⟨hwfFin, hgetFin⟩ := accumInDegRow_spec wi wjs vs tMid t' hwfMid hs hlen
        refine ⟨hwfFin, fun k => ?_⟩
        rw [hgetFin k, hgetMid k]
        simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
          List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ, hin, true_and]
        ring
    · simp only [hin, decide_false, Bool.false_eq_true, ite_false] at hs
      obtain ⟨hwfFin, hgetFin⟩ := accumInDegRow_spec wi wjs vs t t' hwf hs hlen
      refine ⟨hwfFin, fun k => ?_⟩
      rw [hgetFin k]
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
        List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ, hin, false_and, ite_false]
      ring

private theorem accumInDegAll_spec {lutT : BTree ℕ} (allWords : List (RawWord × ℕ × ℕ)) :
    ∀ (wis : List (RawWord × ℕ × ℕ)) (rows : List (List ℤ)) (t t' : BTree ℤ),
      BTree.WF 11 t →
      accumInDegAll (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT allWords wis rows t = some t' →
      rows.length = wis.length →
      (∀ r ∈ rows, r.length = allWords.length) →
      BTree.WF 11 t' ∧
      ∀ k : N4, BTree.get t' k.val = BTree.get t k.val +
        ((List.range wis.length).map (fun i =>
          let wi := (wis[i]?).getD ([], 0, 0)
          let r := (rows[i]?).getD []
          ((List.range allWords.length).map (fun j =>
            let wj := (allWords[j]?).getD ([], 0, 0)
            if (wi.2.1 + wj.2.1 ≤ 4 ∧ wi.2.2 + wj.2.2 ≤ 10) ∧ index4 (wi.1 ++ wj.1) = k then
              (r[j]?).getD 0 else 0)).sum)).sum
  | [], _, t, t', hwf, hs, _, _ => by
    simp only [accumInDegAll, Option.some.injEq] at hs
    subst hs
    exact ⟨hwf, fun _ => by simp⟩
  | _ :: _, [], _, _, _, hs, _, _ => by simp [accumInDegAll] at hs
  | wi :: wis, r :: rs, t, t', hwf, hs, hlen, hrm => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    unfold accumInDegAll at hs
    cases hrow : accumInDegRow (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT wi allWords r t with
    | none => simp [hrow] at hs
    | some tMid =>
      rw [hrow] at hs
      try dsimp only at hs
      obtain ⟨hwfMid, hgetMid⟩ := accumInDegRow_spec wi allWords r t tMid hwf hrow (hrm r (by simp))
      obtain ⟨hwfFin, hgetFin⟩ := accumInDegAll_spec allWords wis rs tMid t' hwfMid hs hlen
        (fun x hx => hrm x (List.mem_cons_of_mem _ hx))
      refine ⟨hwfFin, fun k => ?_⟩
      rw [hgetFin k, hgetMid k]
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
        List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
      ring

def checkLfwdSRow (col0T : BTree ℤ) (k : ℕ) : ℕ → List ℤ → Bool
  | _, [] => true
  | l, x :: xs =>
    let rhs := (if l == 0 then BTree.get col0T k else 0) + (if k == 0 then BTree.get col0T l else 0)
    eqIntH (2 * x) rhs && checkLfwdSRow col0T k (l + 1) xs

def checkLfwdSMat (col0T : BTree ℤ) : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | k, r :: rs => checkLfwdSRow col0T k 0 r && checkLfwdSMat col0T (k + 1) rs

private theorem checkLfwdSRow_spec (col0T : BTree ℤ) (k : ℕ) :
    ∀ (off : ℕ) (xs : List ℤ),
      checkLfwdSRow col0T k off xs = true →
      ∀ l < xs.length,
        2 * (xs[l]?).getD 0 =
          (if off + l = 0 then BTree.get col0T k else 0) +
          (if k = 0 then BTree.get col0T (off + l) else 0)
  | _, [], _, l, hl => by simp at hl
  | off, x :: xs, h, 0, _ => by
    simp only [checkLfwdSRow, Bool.and_eq_true] at h
    have he := eqIntH_eq h.1
    have hb1 : (off == 0) = decide (off = 0) := by cases off <;> rfl
    have hb2 : (k == 0) = decide (k = 0) := by cases k <;> rfl
    rw [hb1, hb2] at he
    simpa using he
  | off, x :: xs, h, l + 1, hl => by
    simp only [checkLfwdSRow, Bool.and_eq_true] at h
    have ih := checkLfwdSRow_spec col0T k (off + 1) xs h.2 l (by simpa using hl)
    rw [show off + 1 + l = off + (l + 1) by omega] at ih
    simpa using ih

private theorem checkLfwdSMat_spec (col0T : BTree ℤ) :
    ∀ (off : ℕ) (rs : List (List ℤ)),
      checkLfwdSMat col0T off rs = true →
      (∀ r ∈ rs, r.length = 580) →
      ∀ k < rs.length, ∀ l < 580,
        2 * (((rs[k]?).getD [])[l]?).getD 0 =
          (if l = 0 then BTree.get col0T (off + k) else 0) +
          (if off + k = 0 then BTree.get col0T l else 0)
  | _, [], _, _, k, hk, _, _ => by simp at hk
  | off, r :: rs, h, hrm, 0, _, l, hl => by
    simp only [checkLfwdSMat, Bool.and_eq_true] at h
    have hrLen : r.length = 580 := hrm r (by simp)
    have hr := checkLfwdSRow_spec col0T off 0 r h.1 l (by omega)
    simpa using hr
  | off, r :: rs, h, hrm, k + 1, hk, l, hl => by
    simp only [checkLfwdSMat, Bool.and_eq_true] at h
    have ih := checkLfwdSMat_spec col0T (off + 1) rs h.2
      (fun x hx => hrm x (List.mem_cons_of_mem _ hx)) k (by simpa using hk) l hl
    rw [show off + 1 + k = off + (k + 1) by omega] at ih
    simpa using ih

def checkLfwdSDirect (tabW tabL : FortyBoxArray.Rows) : Bool :=
  let wRows := tabW.toList.map Array.toList
  let lRows := tabL.toList.map Array.toList
  if !(decide (wRows.length = 580) && decide (lRows.length = 580) &&
       wRows.all (fun r => decide (r.length = 580)) &&
       lRows.all (fun r => decide (r.length = 580))) then false
  else
    let allWords : List (RawWord × ℕ × ℕ) :=
      Frontier580WordCache.cache.toList.map (fun w => (w, w.length, FrontierWords.cost w))
    match strictOfList forceListNat [] 11 Frontier580WordCache.cache.toList,
          strictBuildLutTree with
    | .val cacheT, .val lutT =>
      match accumInDegAll cacheT lutT allWords allWords wRows (BTree.zero 11) with
      | none => false
      | some col0T => checkLfwdSMat col0T 0 lRows
    | _, _ => false

theorem lfwdS_eq_of_check {tabW tabL : FortyBoxArray.Rows} {D : ℤ} (hD : 0 < D)
    (hchk : checkLfwdSDirect tabW tabL = true) :
    LfwdS (toReal (rationalTable (FortyBoxArray.read tabW : Matrix N4 N4 ℤ) D)) =
      toReal (rationalTable (FortyBoxArray.read tabL : Matrix N4 N4 ℤ) D) := by
  unfold checkLfwdSDirect at hchk
  set wRows := tabW.toList.map Array.toList
  set lRows := tabL.toList.map Array.toList
  dsimp only at hchk
  by_cases hrect : (decide (wRows.length = 580) && decide (lRows.length = 580) &&
       wRows.all (fun r => decide (r.length = 580)) &&
       lRows.all (fun r => decide (r.length = 580))) = true
  · rw [hrect] at hchk
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hchk
    rw [strictOfList_eq forceListNat forceListNat_eq, strictBuildLutTree_eq] at hchk
    try dsimp only at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrect
    rcases hrect with ⟨⟨⟨hwLen, hlLen⟩, hwMem⟩, hlMem⟩
    set allWords : List (RawWord × ℕ × ℕ) :=
      Frontier580WordCache.cache.toList.map (fun w => (w, w.length, FrontierWords.cost w))
    have haLen : allWords.length = 580 := by
      simp [allWords, Frontier580WordCache.linked, length_words4]
    have haGet (i : N4) : (allWords[i.val]?).getD ([], 0, 0) =
        (indexedWord4 i, (indexedWord4 i).length, FrontierWords.cost (indexedWord4 i)) := by
      have hi : i.val < words4.length := by rw [length_words4]; exact i.isLt
      simp [allWords, Frontier580WordCache.linked, List.getElem?_map, List.getElem?_eq_getElem hi,
        indexedWord4, List.get_eq_getElem]
    cases hacc : accumInDegAll (BTree.ofList [] 11 Frontier580WordCache.cache.toList) buildLutTree allWords allWords wRows (BTree.zero 11) with
    | none => rw [hacc] at hchk; cases hchk
    | some col0T =>
      rw [hacc] at hchk
      try dsimp only at hchk
      obtain ⟨_, hCol0⟩ := accumInDegAll_spec allWords allWords wRows (BTree.zero 11) col0T
        (BTree.wf_zero 11) hacc (hwLen.trans haLen.symm) (fun r hr => (hwMem r hr).trans haLen.symm)
      have hCol0Sum (k : N4) : BTree.get col0T k.val =
          ∑ i : N4, ∑ j : N4,
            if inDeg i j ∧ index4 (indexedWord4 i ++ indexedWord4 j) = k then
              (FortyBoxArray.read tabW : Matrix N4 N4 ℤ) i j else 0 := by
        rw [hCol0 k, BTree.get_zero, zero_add, haLen, list_range_sum 580]
        apply Finset.sum_congr rfl; intro i _
        rw [haGet i, list_range_sum 580]
        apply Finset.sum_congr rfl; intro j _
        rw [haGet j]
        change (if inDeg i j ∧ index4 (indexedWord4 i ++ indexedWord4 j) = k then
            (((wRows[i.val]?).getD [])[j.val]?).getD 0 else 0) = _
        split_ifs
        · simp only [FortyBoxArray.read, get_eq_getDH, wRows, List.getD_eq_getElem?_getD]
        · rfl
      have hMat := checkLfwdSMat_spec col0T 0 lRows hchk hlMem
      ext k l
      have hkl := hMat k.val (by omega) l.val l.isLt
      simp only [Nat.zero_add] at hkl
      have hlRead : (((lRows[k.val]?).getD [])[l.val]?).getD 0 = (FortyBoxArray.read tabL : Matrix N4 N4 ℤ) k l := by
        simp only [FortyBoxArray.read, get_eq_getDH, lRows, List.getD_eq_getElem?_getD]
      rw [hlRead] at hkl
      have hklR : (2 : ℝ) * ((FortyBoxArray.read tabL : Matrix N4 N4 ℤ) k l : ℝ) =
          ((if l = 0 then BTree.get col0T k.val else 0 : ℤ) : ℝ) +
          ((if k = 0 then BTree.get col0T l.val else 0 : ℤ) : ℝ) := by
        have he1 : (l.val = 0) ↔ (l = 0) := by rw [Fin.ext_iff]; rfl
        have he2 : (k.val = 0) ↔ (k = 0) := by rw [Fin.ext_iff]; rfl
        simp only [he1, he2] at hkl
        exact_mod_cast hkl
      have hLfwd (a b : N4) : Lfwd (toReal (rationalTable (FortyBoxArray.read tabW : Matrix N4 N4 ℤ) D)) a b =
          ((if b = 0 then BTree.get col0T a.val else 0 : ℤ) : ℝ) / (D : ℝ) := by
        unfold Lfwd
        by_cases hb0 : b = 0
        · subst hb0
          rw [if_pos rfl, if_pos rfl, hCol0Sum a, Int.cast_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro i _
          rw [Int.cast_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro j _
          split_ifs
          · simp [toReal, rationalTable]
          · simp
        · simp [hb0]
      unfold LfwdS
      rw [hLfwd k l, hLfwd l k]
      simp only [toReal, rationalTable, Rat.cast_div, Rat.cast_intCast]
      have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp
      linarith
  · rw [Bool.eq_false_iff.mpr hrect] at hchk
    cases hchk


#print axioms posDef_quad_nonneg
#print axioms posDef579_quad_nonneg
#print axioms sup_of_delta_checks
#print axioms out_of_delta_checks
#print axioms lfwdS_eq_of_check
end FrontierPriceFwd5
