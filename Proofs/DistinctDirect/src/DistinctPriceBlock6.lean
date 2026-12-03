/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Multi-stratum (`1 ≤ m ≤ 5`) integer assembly (`iscatter6`, `ints6`, `symInt6_eq`),
   symmetry & entrywise L1 bounds, and grouped strict `BTree` checkers & zero-witness
   elaborators for `Block6` (`LF3`/`FHLF2`, `VB4`, `PPT`, `PPT21(2, 1)`, `PPT12(1, 2)`).
   Apache-2.0. -/
import DistinctMultiStrata580
import FrontierPricePPT4

/-! ### 1. `Block6` integer assembly and rational bridge (`m < 6`) -/

namespace Frontier580
open FrontierWords
open Frontier318 (RawWord Pair Term Column lfTerms cutTerms kernelTerms)
set_option maxRecDepth 100000

def checkKernel6 : Bool :=
  (List.range 6).all (fun m => (List.range 10).all (fun a => (List.range 10).all
    (fun b => (kernelTerms m a b).all (fun t => decide (integralTerm t)))))

set_option maxHeartbeats 0 in
theorem checkKernel6_ok : checkKernel6 = true := by decide +kernel

theorem integral_lf6 (m : ℕ) (hm : m < 6) {B : Option ℕ} (p q : Column)
    (hp : p ∈ lfColumns4 B) (hq : q ∈ lfColumns4 B) (t : Term) (ht : t ∈ lfTerms m p q) :
    integralTerm t := by
  have h := List.all_eq_true.mp checkKernel6_ok m (List.mem_range.mpr hm)
  have h' := List.all_eq_true.mp h p.bin (List.mem_range.mpr (column_bound4 hp).1)
  have h'' := List.all_eq_true.mp h' q.bin (List.mem_range.mpr (column_bound4 hq).1)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
  exact of_decide_eq_true (List.all_eq_true.mp h'' k hk)

theorem integral_ppt6 (m : ℕ) (hm : m < 6) {B : ℕ} (p q : ℕ × Pair)
    (hp : p ∈ pptColumns B) (hq : q ∈ pptColumns B) (t : Term) (ht : t ∈ pairTerms m p q) :
    integralTerm t := by
  have h := List.all_eq_true.mp checkKernel6_ok m (List.mem_range.mpr hm)
  have h' := List.all_eq_true.mp h p.1 (List.mem_range.mpr (ppt_bound hp).1)
  have h'' := List.all_eq_true.mp h' q.1 (List.mem_range.mpr (ppt_bound hq).1)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
  exact of_decide_eq_true (List.all_eq_true.mp h'' k hk)

theorem integral_ppt21 (m : ℕ) (hm : m < 6) {B : ℕ} (p q : ℕ × Pair)
    (hp : p ∈ ppt21Columns B) (hq : q ∈ ppt21Columns B) (t : Term) (ht : t ∈ pairTerms m p q) :
    integralTerm t := by
  have h := List.all_eq_true.mp checkKernel6_ok m (List.mem_range.mpr hm)
  have h' := List.all_eq_true.mp h p.1 (List.mem_range.mpr (ppt21_bound hp).1)
  have h'' := List.all_eq_true.mp h' q.1 (List.mem_range.mpr (ppt21_bound hq).1)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
  exact of_decide_eq_true (List.all_eq_true.mp h'' k hk)

theorem integral_ppt12 (m : ℕ) (hm : m < 6) {B : ℕ} (p q : ℕ × Pair)
    (hp : p ∈ ppt12Columns B) (hq : q ∈ ppt12Columns B) (t : Term) (ht : t ∈ pairTerms m p q) :
    integralTerm t := by
  have h := List.all_eq_true.mp checkKernel6_ok m (List.mem_range.mpr hm)
  have h' := List.all_eq_true.mp h p.1 (List.mem_range.mpr (ppt12_bound hp).1)
  have h'' := List.all_eq_true.mp h' q.1 (List.mem_range.mpr (ppt12_bound hq).1)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
  exact of_decide_eq_true (List.all_eq_true.mp h'' k hk)

def iscatter6 (m : ℕ) (x : IntBank4) : Block6 → IntBank4
  | .b5 b => iscatter5 m x b
  | .ppt21 B u => iexpand4 (ppt21Columns B) u (pairTerms m) x
  | .ppt12 B u => iexpand4 (ppt12Columns B) u (pairTerms m) x

def ints6 (m : ℕ) (bs : List Block6) : IntBank4 :=
  bs.foldl (iscatter6 m) izero4

theorem scatter_agrees6 {D : ℕ} (hD : 0 < D) (m : ℕ) (hm : m < 6) (b : Block6)
    {x : Bank4} {v : IntBank4} (hr : agrees4 D x v) :
    agrees4 D (scatter6 D m x b) (iscatter6 m v b) := by
  cases b with
  | ppt21 B u => exact expand_agrees4 hD _ _ _ (fun i hi j hj => integral_ppt21 m hm i j hi hj) hr
  | ppt12 B u => exact expand_agrees4 hD _ _ _ (fun i hi j hj => integral_ppt12 m hm i j hi hj) hr
  | b5 b5 =>
    cases b5 with
    | ppt B u => exact expand_agrees4 hD _ _ _ (fun i hi j hj => integral_ppt6 m hm i j hi hj) hr
    | std b4 =>
      obtain ⟨sh, u⟩ := b4
      cases sh with
      | lf4 B => exact expand_agrees4 hD _ _ _ (fun i hi j hj => integral_lf6 m hm i j hi hj) hr
      | cut4 s => exact expand_agrees4 hD _ _ _ (fun i _ j _ => integral_cut4 i j) hr

theorem assemble_agrees6 {D : ℕ} (hD : 0 < D) (m : ℕ) (hm : m < 6) (bs : List Block6) :
    agrees4 D (assemble6 D m bs) (ints6 m bs) :=
  paired_fold (agrees4 D) _ _ _ _ _ (izero_agrees4 D) (fun _ _ h b _ => scatter_agrees6 hD m hm b h)

theorem symInt6_eq {D : ℕ} (hD : 0 < D) (m : ℕ) (hm : m < 6) (bs : List Block6) (i j : N4) :
    (symInt4 (ints6 m bs) i j : ℚ) = (denom4 D : ℚ) * symmBank4 (assemble6 D m bs) i j := by
  have h := assemble_agrees6 hD m hm bs
  change ((icell4 (ints6 m bs) i j + icell4 (ints6 m bs) j i : ℤ) : ℚ) =
    (denom4 D : ℚ) * ((atCell4 (assemble6 D m bs) i j + atCell4 (assemble6 D m bs) j i) / 2)
  push_cast
  linear_combination -(h i j) / 2 - (h j i) / 2

end Frontier580

/-! ### 2. Symmetry and entrywise L1 bounds (`m < 6`) -/

namespace Frontier580Structural
open Frontier580 Frontier580Character FrontierWords BigOperators
open Frontier318 (RawWord Pair Term Column sorted plusPair swap normal wordPair lfTerms cutTerms kernelTerms)
set_option maxRecDepth 100000

def maxLFWeight6 : Bool :=
  (List.range 6).all (fun m => (List.range 10).all (fun a => (List.range 10).all (fun b =>
    decide (((kernelTerms m a b).map (fun t => |intWeight t.1|)).sum ≤ (2 : ℤ) ^ 56))))

set_option maxHeartbeats 0 in
theorem maxLFWeight6_ok : maxLFWeight6 = true := by decide +kernel

private theorem kernel_swap_sum6 (m a b : ℕ) (f : Term → ℤ) :
    ((kernelTerms m b a).map f).sum =
      ((kernelTerms m a b).map (fun t => f (t.1, swap t.2))).sum := by
  simp only [kernelTerms, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_map, Function.comp_def, swap, add_zero]
  have heq : (b = a) ↔ (a = b) := eq_comm
  simp only [heq]
  ring

private theorem mix_swap_term (t : Term) (p q : ℕ × Pair) (i j : N4) :
    (if index4 (plusPair t.2 (plusPair q.2 (swap p.2))).1 = j ∧
        index4 (plusPair t.2 (plusPair q.2 (swap p.2))).2 = i then intWeight t.1 else 0) =
    (if index4 (plusPair (swap t.2) (plusPair p.2 (swap q.2))).1 = i ∧
        index4 (plusPair (swap t.2) (plusPair p.2 (swap q.2))).2 = j then intWeight t.1 else 0) := by
  have h1 : (plusPair t.2 (plusPair q.2 (swap p.2))).1.Perm (plusPair (swap t.2) (plusPair p.2 (swap q.2))).2 := by
    simp only [plusPair, swap]
    exact List.Perm.append_left _ List.perm_append_comm
  have h2 : (plusPair t.2 (plusPair q.2 (swap p.2))).2.Perm (plusPair (swap t.2) (plusPair p.2 (swap q.2))).1 := by
    simp only [plusPair, swap]
    exact List.Perm.append_left _ List.perm_append_comm
  rw [index4_perm h1, index4_perm h2]
  simp only [and_comm]

private theorem icell4_sym_iexpand_mix (m : ℕ) (cs : List (ℕ × Pair)) (u : Rows) (v : IntBank4)
    (hv : ∀ i j, icell4 v j i = icell4 v i j) (i j : N4) :
    icell4 (iexpand4 cs u (pairTerms m) v) j i = icell4 (iexpand4 cs u (pairTerms m) v) i j := by
  simp only [icell4_iexpand, hv i j]
  apply congrArg (icell4 v i j + ·)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _
  rw [intGram_sym]
  apply congrArg (intGram u p.val q.val * ·)
  simp only [pairTerms, List.map_map, Function.comp_def]
  rw [kernel_swap_sum6 m (cs.get p).1 (cs.get q).1]
  apply congrArg List.sum
  apply List.map_congr_left; intro t _
  rcases t with ⟨wt, ⟨a, b⟩⟩
  exact mix_swap_term (wt, (b, a)) (cs.get p) (cs.get q) i j

theorem icell4_sym_iscatter6 (m : ℕ) (v : IntBank4) (b : Block6)
    (hv : ∀ i j, icell4 v j i = icell4 v i j) (i j : N4) :
    icell4 (iscatter6 m v b) j i = icell4 (iscatter6 m v b) i j := by
  cases b with
  | b5 b5 => exact icell4_sym_iscatter5 m v b5 hv i j
  | ppt21 B u => exact icell4_sym_iexpand_mix m (ppt21Columns B) u v hv i j
  | ppt12 B u => exact icell4_sym_iexpand_mix m (ppt12Columns B) u v hv i j

theorem icell4_sym_ints6 (m : ℕ) (bs : List Block6) (i j : N4) :
    icell4 (ints6 m bs) j i = icell4 (ints6 m bs) i j := by
  have h : ∀ (l : List Block6) (v : IntBank4), (∀ a b, icell4 v b a = icell4 v a b) →
      ∀ a b, icell4 (l.foldl (iscatter6 m) v) b a = icell4 (l.foldl (iscatter6 m) v) a b := by
    intro l
    induction l with
    | nil => intro v hv a b; exact hv a b
    | cons b bs ih =>
      intro v hv a b'
      exact ih (iscatter6 m v b) (icell4_sym_iscatter6 m v b hv) a b'
  exact h bs izero4 (fun a b => by simp [icell4_izero]) i j

theorem symInt4_ints6 (m : ℕ) (bs : List Block6) (i j : N4) :
    symInt4 (ints6 m bs) i j = 2 * icell4 (ints6 m bs) i j := by
  unfold symInt4
  rw [icell4_sym_ints6]
  ring

theorem icell4_abs_lf6 (m : ℕ) (hm : m < 6) (B : Option ℕ) (u : Rows) (v : IntBank4) (i j : N4) :
    |icell4 (iscatter6 m v (.b5 (.std ⟨.lf4 B, u⟩))) i j| ≤
      |icell4 v i j| + rowL1Sq u (lfColumns4 B).length * (2 ^ 56) := by
  apply icell4_abs_iexpand _ _ _ _ _ (by positivity)
  intro a ha b hb
  have ha' := (column_bound4 ha).1
  have hb' := (column_bound4 hb).1
  have h0 := List.all_eq_true.mp maxLFWeight6_ok m (List.mem_range.mpr hm)
  have h1 := List.all_eq_true.mp h0 a.bin (List.mem_range.mpr ha')
  have h2 := List.all_eq_true.mp h1 b.bin (List.mem_range.mpr hb')
  simpa only [lfTerms, List.map_map, Function.comp_def] using of_decide_eq_true h2

theorem icell4_abs_ppt6 (m : ℕ) (hm : m < 6) (B : ℕ) (u : Rows) (v : IntBank4) (i j : N4) :
    |icell4 (iscatter6 m v (.b5 (.ppt B u))) i j| ≤
      |icell4 v i j| + rowL1Sq u (pptColumns B).length * (2 ^ 56) := by
  apply icell4_abs_iexpand _ _ _ _ _ (by positivity)
  intro a ha b hb
  have ha' := (ppt_bound ha).1
  have hb' := (ppt_bound hb).1
  have h0 := List.all_eq_true.mp maxLFWeight6_ok m (List.mem_range.mpr hm)
  have h1 := List.all_eq_true.mp h0 a.1 (List.mem_range.mpr ha')
  have h2 := List.all_eq_true.mp h1 b.1 (List.mem_range.mpr hb')
  simpa only [pairTerms, List.map_map, Function.comp_def] using of_decide_eq_true h2

theorem icell4_abs_ppt21 (m : ℕ) (hm : m < 6) (B : ℕ) (u : Rows) (v : IntBank4) (i j : N4) :
    |icell4 (iscatter6 m v (.ppt21 B u)) i j| ≤
      |icell4 v i j| + rowL1Sq u (ppt21Columns B).length * (2 ^ 56) := by
  apply icell4_abs_iexpand _ _ _ _ _ (by positivity)
  intro a ha b hb
  have ha' := (ppt21_bound ha).1
  have hb' := (ppt21_bound hb).1
  have h0 := List.all_eq_true.mp maxLFWeight6_ok m (List.mem_range.mpr hm)
  have h1 := List.all_eq_true.mp h0 a.1 (List.mem_range.mpr ha')
  have h2 := List.all_eq_true.mp h1 b.1 (List.mem_range.mpr hb')
  simpa only [pairTerms, List.map_map, Function.comp_def] using of_decide_eq_true h2

theorem icell4_abs_ppt12 (m : ℕ) (hm : m < 6) (B : ℕ) (u : Rows) (v : IntBank4) (i j : N4) :
    |icell4 (iscatter6 m v (.ppt12 B u)) i j| ≤
      |icell4 v i j| + rowL1Sq u (ppt12Columns B).length * (2 ^ 56) := by
  apply icell4_abs_iexpand _ _ _ _ _ (by positivity)
  intro a ha b hb
  have ha' := (ppt12_bound ha).1
  have hb' := (ppt12_bound hb).1
  have h0 := List.all_eq_true.mp maxLFWeight6_ok m (List.mem_range.mpr hm)
  have h1 := List.all_eq_true.mp h0 a.1 (List.mem_range.mpr ha')
  have h2 := List.all_eq_true.mp h1 b.1 (List.mem_range.mpr hb')
  simpa only [pairTerms, List.map_map, Function.comp_def] using of_decide_eq_true h2

end Frontier580Structural

/-! ### 3. `kxTab6` (`1 ≤ m ≤ 5`) and generalized `LF`, `PPT`, `PPT21`, `PPT12` checkers -/

namespace DistinctPriceBlock6
open Lean Elab Command Meta
open Frontier580 Frontier580Character Frontier580Structural FrontierPriceVB4 FrontierPriceLF4 FrontierPricePPT4
open FrontierWords BigOperators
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

frontier_trial kxTab3 := kxTabDef 3
frontier_trial kxTab4 := kxTabDef 4
frontier_trial kxTab5 := kxTabDef 5

def kxTab6 (m : ℕ) : FortyBoxArray.Rows :=
  if m = 1 then kxTab1
  else if m = 2 then kxTab2
  else if m = 3 then kxTab3
  else if m = 4 then kxTab4
  else kxTab5

theorem kxTabOk3 : (List.range 10).all (fun a => (List.range 10).all (fun b =>
    decide (item (row kxTab3 a) b = kxFastInt 3 a b))) = true := by decide +kernel
theorem kxTabOk4 : (List.range 10).all (fun a => (List.range 10).all (fun b =>
    decide (item (row kxTab4 a) b = kxFastInt 4 a b))) = true := by decide +kernel
theorem kxTabOk5 : (List.range 10).all (fun a => (List.range 10).all (fun b =>
    decide (item (row kxTab5 a) b = kxFastInt 5 a b))) = true := by decide +kernel

theorem kxDiagInt6_eq (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 5) :
    intWeight ((10 : ℚ) / FrontierWords.psi - (m : ℚ)) = kxDiagInt m := by
  by_cases h1 : m = 1; · subst h1; unfold intWeight weightScale FrontierWords.psi kxDiagInt; norm_num
  by_cases h2 : m = 2; · subst h2; unfold intWeight weightScale FrontierWords.psi kxDiagInt; norm_num
  by_cases h3 : m = 3; · subst h3; unfold intWeight weightScale FrontierWords.psi kxDiagInt; norm_num
  by_cases h4 : m = 4; · subst h4; unfold intWeight weightScale FrontierWords.psi kxDiagInt; norm_num
  have h5 : m = 5 := by omega
  subst h5; unfold intWeight weightScale FrontierWords.psi kxDiagInt; norm_num

theorem kxOffInt6_eq (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 5) : intWeight ((0 : ℚ) - (m : ℚ)) = kxOffInt m := by
  by_cases h1 : m = 1; · subst h1; unfold intWeight weightScale kxOffInt; norm_num
  by_cases h2 : m = 2; · subst h2; unfold intWeight weightScale kxOffInt; norm_num
  by_cases h3 : m = 3; · subst h3; unfold intWeight weightScale kxOffInt; norm_num
  by_cases h4 : m = 4; · subst h4; unfold intWeight weightScale kxOffInt; norm_num
  have h5 : m = 5 := by omega
  subst h5; unfold intWeight weightScale kxOffInt; norm_num

theorem kxFastInt6_eq (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 5) (a b : Fin 10) :
    kxFastInt m a.val b.val =
      intWeight ((if a.val = b.val then (10 : ℚ) / FrontierWords.psi else 0) - (m : ℚ)) +
        (if b.val ≤ a.val then ((taps (a.val - b.val)).map (fun cw => intWeight cw.2 * item xLet cw.1)).sum else 0) := by
  unfold kxFastInt
  congr 1
  · split_ifs with hab
    · exact (kxDiagInt6_eq m hm).symm
    · exact (kxOffInt6_eq m hm).symm
  · split_ifs with hba
    · have hd : a.val - b.val < 10 := by omega
      rw [← tapInt_eq ⟨a.val - b.val, hd⟩, List.map_map]
      rfl
    · rfl

theorem kxTab6_eq (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 5) (a b : Fin 10) :
    item (row (kxTab6 m) a.val) b.val = kxVal m a.val b.val := by
  have h1 : item (row (kxTab6 m) a.val) b.val = kxFastInt m a.val b.val := by
    by_cases h1m : m = 1
    · subst h1m; simp only [kxTab6, ite_true]
      exact of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp kxTabOk1 a.val (List.mem_range.mpr a.isLt)) b.val (List.mem_range.mpr b.isLt))
    by_cases h2m : m = 2
    · subst h2m; simp only [kxTab6, show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true]
      exact of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp kxTabOk2 a.val (List.mem_range.mpr a.isLt)) b.val (List.mem_range.mpr b.isLt))
    by_cases h3m : m = 3
    · subst h3m; simp only [kxTab6, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false, ite_true]
      exact of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp kxTabOk3 a.val (List.mem_range.mpr a.isLt)) b.val (List.mem_range.mpr b.isLt))
    by_cases h4m : m = 4
    · subst h4m; simp only [kxTab6, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 3 by decide, ite_false, ite_true]
      exact of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp kxTabOk4 a.val (List.mem_range.mpr a.isLt)) b.val (List.mem_range.mpr b.isLt))
    have h5m : m = 5 := by omega
    subst h5m
    simp only [kxTab6, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide,
      show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ite_false]
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp kxTabOk5 a.val (List.mem_range.mpr a.isLt)) b.val (List.mem_range.mpr b.isLt))
  rw [h1, kxFastInt6_eq m hm a b]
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

theorem kxT6_eq (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 5) (a b : Fin 10) :
    BTree.get (BTree.get (BTree.ofList (BTree.zero 4) 4 ((kxTab6 m).toList.map (fun r => BTree.ofList 0 4 r.toList))) a.val) b.val =
      kxVal m a.val b.val := by
  rw [BTree.get_ofList _ 4 _ a.val (by omega), List.getElem?_map]
  cases hrow : (kxTab6 m).toList[a.val]? with
  | none =>
    have hrow' : (kxTab6 m)[a.val]? = none := by simpa [Array.getElem?_toList] using hrow
    simp only [Option.map_none, Option.getD_none, BTree.get_zero]
    simpa [row, item, hrow'] using kxTab6_eq m hm a b
  | some ra =>
    have hrow' : (kxTab6 m)[a.val]? = some ra := by simpa [Array.getElem?_toList] using hrow
    simp only [Option.map_some, Option.getD_some]
    rw [BTree.get_ofList 0 4 _ b.val (by omega)]
    simpa [row, item, Array.getElem?_toList, hrow'] using kxTab6_eq m hm a b

/-! ### 4. `checkLfDirect6` (`1 ≤ m ≤ 5`) -/

def checkLfDirect6 (m : ℕ) (B : Option ℕ) (u : Frontier580.Rows) (colArr : Array ℤ) : Bool :=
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
            strictOfList forceBTreeInt (BTree.zero 4) 4 ((kxTab6 m).toList.map (fun r => BTree.ofList 0 4 r.toList)),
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

/-! ### 5. Unified `PPT` / `PPT21` / `PPT12` checker `checkPptMix` (`1 ≤ m ≤ 5`) -/

def ppt21Cols (B : ℕ) : List (ℕ × Pair) := (List.range 10).flatMap (fun a =>
  let ws := (Frontier580WordCache.cache.toList.take 318).filter (fun (w : RawWord) =>
    decide (w.length ≤ 2 ∧ FrontierWords.cost w ≤ min (9 - a) B))
  let vs := (Frontier580WordCache.cache.toList.take 318).filter (fun (v : RawWord) =>
    decide (v.length ≤ 1 ∧ FrontierWords.cost v ≤ min a (10 - B)))
  ws.flatMap (fun w => vs.map (fun v => (a, (w, v)))))

def ppt12Cols (B : ℕ) : List (ℕ × Pair) := (List.range 10).flatMap (fun a =>
  let ws := (Frontier580WordCache.cache.toList.take 318).filter (fun (w : RawWord) =>
    decide (w.length ≤ 1 ∧ FrontierWords.cost w ≤ min (9 - a) B))
  let vs := (Frontier580WordCache.cache.toList.take 318).filter (fun (v : RawWord) =>
    decide (v.length ≤ 2 ∧ FrontierWords.cost v ≤ min a (10 - B)))
  ws.flatMap (fun w => vs.map (fun v => (a, (w, v)))))

theorem ppt21Columns_eq (B : ℕ) : ppt21Columns B = ppt21Cols B := by
  unfold ppt21Columns ppt21Cols
  rw [Frontier580WordCache.linked, words4_take]

theorem ppt12Columns_eq (B : ℕ) : ppt12Columns B = ppt12Cols B := by
  unfold ppt12Columns ppt12Cols
  rw [Frontier580WordCache.linked, words4_take]

def cacheWord (k : ℕ) : RawWord := (Frontier580WordCache.cache[k]?).getD []

def buildMixInfos (nw nv : ℕ) (cacheT : BTree RawWord) (lutT : BTree ℕ) (xVecT : BTree ℤ) :
    List (ℕ × Pair) → Option (List PptInfo)
  | [] => some []
  | c :: cs =>
    if decide (c.1 < 10) then
      match lookupIdx cacheT lutT c.2.1, lookupIdx cacheT lutT c.2.2, buildMixInfos nw nv cacheT lutT xVecT cs with
      | some wc, some vc, some rest =>
        if decide (wc < nw ∧ vc < nv ∧ c.2.1 = BTree.get cacheT wc ∧ c.2.2 = BTree.get cacheT vc) then
          match forcePptInfo (c.1, wc, vc, BTree.get xVecT wc, BTree.get xVecT vc) with
          | .val inf => some (inf :: rest)
          | .dummy => none
        else none
      | _, _, _ => none
    else none

theorem buildMixInfos_spec {nw nv : ℕ} {lutT : BTree ℕ} :
    ∀ (cs : List (ℕ × Pair)) (infos : List PptInfo),
      buildMixInfos nw nv (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT
        (BTree.ofList 0 11 xVec.toList) cs = some infos →
      infos.length = cs.length ∧
      ∀ (p : ℕ) (hp : p < cs.length),
        let c := cs[p]'hp
        let inf := (infos[p]?).getD pptInfoDflt
        c.1 < 10 ∧ inf.1 = c.1 ∧
        inf.2.1 < nw ∧ cacheWord inf.2.1 = c.2.1 ∧
        inf.2.2.1 < nv ∧ cacheWord inf.2.2.1 = c.2.2 ∧
        inf.2.2.2.1 = mon xField c.2.1 ∧ inf.2.2.2.2 = mon xField c.2.2 := by
  intro cs
  induction cs with
  | nil =>
    intro infos h
    simp only [buildMixInfos, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hp => by simp at hp⟩
  | cons c cs ih =>
    intro infos h
    unfold buildMixInfos at h
    split_ifs at h with hbin
    cases hw : lookupIdx (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT c.2.1 <;>
      cases hv : lookupIdx (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT c.2.2 <;>
      cases hr : buildMixInfos nw nv (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT
        (BTree.ofList 0 11 xVec.toList) cs <;>
      simp [hw, hv, hr] at h
    rename_i wc vc rest
    rcases h with ⟨⟨hwcN, hvcN, hcw, hcv⟩, h⟩
    rw [forcePptInfo_eq] at h
    try dsimp only at h
    obtain rfl := Option.some.inj h
    have hbin' : c.1 < 10 := of_decide_eq_true hbin
    obtain ⟨hwc580, _⟩ := lookupIdx_spec hw
    obtain ⟨hvc580, _⟩ := lookupIdx_spec hv
    rw [BTree.get_ofList [] 11 _ wc (by omega), Array.getElem?_toList] at hcw
    rw [BTree.get_ofList [] 11 _ vc (by omega), Array.getElem?_toList] at hcv
    have hcw_idx : c.2.1 = indexedWord4 ⟨wc, hwc580⟩ := by rw [hcw, Frontier580WordCache.entry ⟨wc, hwc580⟩]
    have hcv_idx : c.2.2 = indexedWord4 ⟨vc, hvc580⟩ := by rw [hcv, Frontier580WordCache.entry ⟨vc, hvc580⟩]
    have hxw : BTree.get (BTree.ofList 0 11 xVec.toList) wc = mon xField c.2.1 := by
      rw [BTree.get_ofList 0 11 _ wc (by omega), Array.getElem?_toList]
      simpa [item, hcw_idx] using xVec_eq ⟨wc, hwc580⟩
    have hxv : BTree.get (BTree.ofList 0 11 xVec.toList) vc = mon xField c.2.2 := by
      rw [BTree.get_ofList 0 11 _ vc (by omega), Array.getElem?_toList]
      simpa [item, hcv_idx] using xVec_eq ⟨vc, hvc580⟩
    obtain ⟨hlen, hrest⟩ := ih rest hr
    refine ⟨by simp [hlen], fun p hp => ?_⟩
    cases p with
    | zero =>
      simp [List.getElem_cons_zero, hbin', hwcN, hvcN, cacheWord, hcw.symm, hcv.symm, hxw, hxv]
    | succ p' =>
      simpa only [List.getElem_cons_succ, List.getElem?_cons_succ] using hrest p' (by simpa using hp)

def buildMixLeftVec (nv cols rank : ℕ) (infoT : BTree PptInfo) (uColT : BTree (List ℤ)) (g1 : ℕ) : List ℤ :=
  (List.range cols).foldl (fun acc p =>
    let inf := BTree.get infoT p
    if decide (nv * inf.1 + inf.2.2.1 = g1) then
      match forceListInt (vecAddScaled inf.2.2.2.1 acc (BTree.get uColT p)) with
      | .val next => next
      | .dummy => acc
    else acc) (List.replicate rank 0)

def buildMixRightVec (nw cols rank : ℕ) (infoT : BTree PptInfo) (uColT : BTree (List ℤ)) (g2 : ℕ) : List ℤ :=
  (List.range cols).foldl (fun acc q =>
    let inf := BTree.get infoT q
    if decide (nw * inf.1 + inf.2.1 = g2) then
      match forceListInt (vecAddScaled inf.2.2.2.2 acc (BTree.get uColT q)) with
      | .val next => next
      | .dummy => acc
    else acc) (List.replicate rank 0)

theorem buildMixLeftVec_spec (nv cols rank : ℕ) (infoT : BTree PptInfo) (uColT : BTree (List ℤ))
    (huLen : ∀ p < cols, (BTree.get uColT p).length = rank) (g1 : ℕ) :
    (buildMixLeftVec nv cols rank infoT uColT g1).length = rank ∧
    ∀ r < rank, ((buildMixLeftVec nv cols rank infoT uColT g1)[r]?).getD 0 =
      ∑ p ∈ Finset.range cols,
        let inf := BTree.get infoT p
        if nv * inf.1 + inf.2.2.1 = g1 then ((BTree.get uColT p)[r]?).getD 0 * inf.2.2.2.1 else 0 := by
  unfold buildMixLeftVec
  simp only [forceListInt_eq]
  have hgen : ∀ n ≤ cols,
      let v := (List.range n).foldl (fun acc p =>
        let inf := BTree.get infoT p
        if decide (nv * inf.1 + inf.2.2.1 = g1) then
          vecAddScaled inf.2.2.2.1 acc (BTree.get uColT p)
        else acc) (List.replicate rank 0)
      v.length = rank ∧ ∀ r < rank, (v[r]?).getD 0 =
        ∑ p ∈ Finset.range n,
          let inf := BTree.get infoT p
          if nv * inf.1 + inf.2.2.1 = g1 then ((BTree.get uColT p)[r]?).getD 0 * inf.2.2.2.1 else 0 := by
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
        if decide (nv * inf.1 + inf.2.2.1 = g1) then
          vecAddScaled inf.2.2.2.1 acc (BTree.get uColT p)
        else acc) (List.replicate rank 0)
      have hum : (BTree.get uColT m).length = rank := huLen m (by omega)
      split_ifs with hc
      · have hc' := of_decide_eq_true hc
        refine ⟨by rw [vecAddScaled_length, hmLen], fun r hr => ?_⟩
        rw [vecAddScaled_getD _ prev _ (hmLen.trans hum.symm) r (hmLen ▸ hr), hmGet r hr, Finset.sum_range_succ]
        simp [hc']
      · have hc' : ¬(nv * (BTree.get infoT m).1 + (BTree.get infoT m).2.2.1 = g1) := by simpa using hc
        refine ⟨hmLen, fun r hr => ?_⟩
        rw [hmGet r hr, Finset.sum_range_succ]
        simp [hc']
  exact hgen cols le_rfl

theorem buildMixRightVec_spec (nw cols rank : ℕ) (infoT : BTree PptInfo) (uColT : BTree (List ℤ))
    (huLen : ∀ q < cols, (BTree.get uColT q).length = rank) (g2 : ℕ) :
    (buildMixRightVec nw cols rank infoT uColT g2).length = rank ∧
    ∀ r < rank, ((buildMixRightVec nw cols rank infoT uColT g2)[r]?).getD 0 =
      ∑ q ∈ Finset.range cols,
        let inf := BTree.get infoT q
        if nw * inf.1 + inf.2.1 = g2 then ((BTree.get uColT q)[r]?).getD 0 * inf.2.2.2.2 else 0 := by
  unfold buildMixRightVec
  simp only [forceListInt_eq]
  have hgen : ∀ n ≤ cols,
      let v := (List.range n).foldl (fun acc q =>
        let inf := BTree.get infoT q
        if decide (nw * inf.1 + inf.2.1 = g2) then
          vecAddScaled inf.2.2.2.2 acc (BTree.get uColT q)
        else acc) (List.replicate rank 0)
      v.length = rank ∧ ∀ r < rank, (v[r]?).getD 0 =
        ∑ q ∈ Finset.range n,
          let inf := BTree.get infoT q
          if nw * inf.1 + inf.2.1 = g2 then ((BTree.get uColT q)[r]?).getD 0 * inf.2.2.2.2 else 0 := by
    intro n hn
    induction n with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, List.length_replicate, Finset.range_zero, Finset.sum_empty]
      exact ⟨trivial, fun r hr => by simp [hr]⟩
    | succ m ih =>
      obtain ⟨hmLen, hmGet⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range m).foldl (fun acc q =>
        let inf := BTree.get infoT q
        if decide (nw * inf.1 + inf.2.1 = g2) then
          vecAddScaled inf.2.2.2.2 acc (BTree.get uColT q)
        else acc) (List.replicate rank 0)
      have hum : (BTree.get uColT m).length = rank := huLen m (by omega)
      split_ifs with hc
      · have hc' := of_decide_eq_true hc
        refine ⟨by rw [vecAddScaled_length, hmLen], fun r hr => ?_⟩
        rw [vecAddScaled_getD _ prev _ (hmLen.trans hum.symm) r (hmLen ▸ hr), hmGet r hr, Finset.sum_range_succ]
        simp [hc']
      · have hc' : ¬(nw * (BTree.get infoT m).1 + (BTree.get infoT m).2.1 = g2) := by simpa using hc
        refine ⟨hmLen, fun r hr => ?_⟩
        rw [hmGet r hr, Finset.sum_range_succ]
        simp [hc']
  exact hgen cols le_rfl

def mixCellWeight (nw nv m : ℕ) (g1 : Fin (10 * nv)) (g2 : Fin (10 * nw)) (j : N4) : ℤ :=
  let a1 := g1.val / nv
  let iv1 := g1.val % nv
  let a2 := g2.val / nw
  let iw2 := g2.val % nw
  let bw := cacheWord iv1 ++ cacheWord iw2
  (if index4 bw = j then kxVal m a1 a2 else 0) +
  (if a1 ≤ a2 then ∑ c : Fin 20, if index4 (c.val :: bw) = j then tapWt (a2 - a1) c.val else 0 else 0)

theorem mix_grouped_eq {nw nv : ℕ} (hnw : 0 < nw) (hnv : 0 < nv) (m : ℕ) {cols : ℕ}
    (g : Fin cols → Fin cols → ℤ)
    (aOf : Fin cols → Fin 10) (wcOf : Fin cols → Fin nw) (vcOf : Fin cols → Fin nv)
    (H : Fin (10 * nv) → Fin (10 * nw) → ℤ)
    (hH : ∀ g1 g2, H g1 g2 =
      ∑ p : Fin cols, ∑ q : Fin cols,
        if (nv * (aOf p).val + (vcOf p).val = g1.val) ∧
           (nw * (aOf q).val + (wcOf q).val = g2.val) then
          g p q * (mon xField (cacheWord (wcOf p).val) * mon xField (cacheWord (vcOf q).val))
        else 0)
    (j : N4) :
    (∑ p : Fin cols, ∑ q : Fin cols,
      pptPairTerm m (g p q)
        ((aOf p).val, (cacheWord (wcOf p).val, cacheWord (vcOf p).val))
        ((aOf q).val, (cacheWord (wcOf q).val, cacheWord (vcOf q).val)) j) =
    ∑ g2 : Fin (10 * nw), ∑ g1 : Fin (10 * nv), H g1 g2 * mixCellWeight nw nv m g1 g2 j := by
  simp_rw [hH, Finset.sum_mul]
  trans (∑ p : Fin cols, ∑ q : Fin cols, ∑ g2 : Fin (10 * nw), ∑ g1 : Fin (10 * nv),
      (if (nv * (aOf p).val + (vcOf p).val = g1.val) ∧
          (nw * (aOf q).val + (wcOf q).val = g2.val) then
        g p q * (mon xField (cacheWord (wcOf p).val) * mon xField (cacheWord (vcOf q).val)) else 0) *
      mixCellWeight nw nv m g1 g2 j)
  · apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
    unfold pptPairTerm
    rw [ppt_kernel_split m _ _ (aOf q).isLt j]
    let gp : Fin (10 * nv) := ⟨nv * (aOf p).val + (vcOf p).val, by
      have ha := (aOf p).isLt; have hv := (vcOf p).isLt; nlinarith⟩
    let gq : Fin (10 * nw) := ⟨nw * (aOf q).val + (wcOf q).val, by
      have ha := (aOf q).isLt; have hw := (wcOf q).isLt; nlinarith⟩
    symm
    rw [Finset.sum_eq_single gq
        (fun g2 _ hg2 => by
          apply Finset.sum_eq_zero; intro g1 _
          have hne : gq.val ≠ g2.val := fun e => hg2 (Fin.ext e.symm)
          dsimp [gq] at hne; simp [hne])
        (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single gp
        (fun g1 _ hg1 => by
          have hne : gp.val ≠ g1.val := fun e => hg1 (Fin.ext e.symm)
          dsimp [gp] at hne; simp [hne])
        (fun h => absurd (Finset.mem_univ _) h)]
    have hgp : gp.val / nv = (aOf p).val ∧ gp.val % nv = (vcOf p).val := by
      dsimp [gp]
      exact ⟨by rw [Nat.mul_add_div hnv, Nat.div_eq_of_lt (vcOf p).isLt, add_zero],
             by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (vcOf p).isLt]⟩
    have hgq : gq.val / nw = (aOf q).val ∧ gq.val % nw = (wcOf q).val := by
      dsimp [gq]
      exact ⟨by rw [Nat.mul_add_div hnw, Nat.div_eq_of_lt (wcOf q).isLt, add_zero],
             by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (wcOf q).isLt]⟩
    dsimp only [gp, gq, mixCellWeight] at hgp hgq ⊢
    rw [hgp.1, hgp.2, hgq.1, hgq.2]
    simp only [and_self, ite_true]
    ring
  · trans (∑ p : Fin cols, ∑ g2 : Fin (10 * nw), ∑ q : Fin cols, ∑ g1 : Fin (10 * nv),
        (if (nv * (aOf p).val + (vcOf p).val = g1.val) ∧
            (nw * (aOf q).val + (wcOf q).val = g2.val) then
          g p q * (mon xField (cacheWord (wcOf p).val) * mon xField (cacheWord (vcOf q).val)) else 0) *
        mixCellWeight nw nv m g1 g2 j)
    · apply Finset.sum_congr rfl; intro p _; exact Finset.sum_comm
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro g2 _
    trans (∑ p : Fin cols, ∑ g1 : Fin (10 * nv), ∑ q : Fin cols,
        (if (nv * (aOf p).val + (vcOf p).val = g1.val) ∧
            (nw * (aOf q).val + (wcOf q).val = g2.val) then
          g p q * (mon xField (cacheWord (wcOf p).val) * mon xField (cacheWord (vcOf q).val)) else 0) *
        mixCellWeight nw nv m g1 g2 j)
    · apply Finset.sum_congr rfl; intro p _; exact Finset.sum_comm
    exact Finset.sum_comm

theorem sum_mix_g1_split {nw nv : ℕ} (hnv : 0 < nv) (m : ℕ)
    (H : Fin (10 * nv) → Fin (10 * nw) → ℤ) (g2 : Fin (10 * nw)) (j : N4) :
    (∑ g1 : Fin (10 * nv), H g1 g2 * mixCellWeight nw nv m g1 g2 j) =
    ∑ iv1 : Fin nv,
      let a2 := g2.val / nw
      let iw2 := g2.val % nw
      let bw := cacheWord iv1.val ++ cacheWord iw2
      (if index4 bw = j then
        ∑ a1 : Fin 10, kxVal m a1.val a2 * H ⟨nv * a1.val + iv1.val, by have := a1.isLt; have := iv1.isLt; nlinarith⟩ g2 else 0) +
      (∑ c : Fin 20, if index4 (c.val :: bw) = j then
        ∑ a1 : Fin 10, (if a1.val ≤ a2 then tapWt (a2 - a1.val) c.val * H ⟨nv * a1.val + iv1.val, by have := a1.isLt; have := iv1.isLt; nlinarith⟩ g2 else 0)
       else 0) := by
  let e1 : (Fin nv × Fin 10) ≃ Fin (10 * nv) :=
    { toFun := fun x => ⟨nv * x.2.val + x.1.val, by have := x.2.isLt; have := x.1.isLt; nlinarith⟩
      invFun := fun k => (⟨k.val % nv, Nat.mod_lt _ hnv⟩,
        ⟨k.val / nv, (Nat.div_lt_iff_lt_mul hnv).mpr (by linarith [k.isLt])⟩)
      left_inv := fun ⟨iv, a⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt iv.isLt]
        · rw [Nat.mul_add_div hnv, Nat.div_eq_of_lt iv.isLt, add_zero]
      right_inv := fun k => by
        apply Fin.ext; dsimp
        exact Nat.div_add_mod k.val nv }
  rw [← Equiv.sum_comp e1, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro iv1 _
  have hterm (a1 : Fin 10) :
      H (e1 (iv1, a1)) g2 * mixCellWeight nw nv m (e1 (iv1, a1)) g2 j =
      (if index4 (cacheWord iv1.val ++ cacheWord (g2.val % nw)) = j then
        kxVal m a1.val (g2.val / nw) * H ⟨nv * a1.val + iv1.val, by have := a1.isLt; have := iv1.isLt; nlinarith⟩ g2 else 0) +
      (∑ c : Fin 20, if index4 (c.val :: (cacheWord iv1.val ++ cacheWord (g2.val % nw))) = j then
        if a1.val ≤ g2.val / nw then
          tapWt (g2.val / nw - a1.val) c.val * H ⟨nv * a1.val + iv1.val, by have := a1.isLt; have := iv1.isLt; nlinarith⟩ g2 else 0
       else 0) := by
    have hd : (nv * a1.val + iv1.val) / nv = a1.val := by
      rw [Nat.mul_add_div hnv, Nat.div_eq_of_lt iv1.isLt, add_zero]
    have hm : (nv * a1.val + iv1.val) % nv = iv1.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt iv1.isLt]
    have he1 : e1 (iv1, a1) = ⟨nv * a1.val + iv1.val, by have := a1.isLt; have := iv1.isLt; nlinarith⟩ := rfl
    have he1v : (e1 (iv1, a1)).val = nv * a1.val + iv1.val := rfl
    dsimp only [mixCellWeight]
    rw [he1v, hd, hm, he1, mul_add]
    congr 1
    · split_ifs <;> ring
    · split_ifs with hle
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; split_ifs <;> ring
      · rw [mul_zero]; symm; apply Finset.sum_eq_zero; intro c _; simp
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · split_ifs <;> simp
  · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c _
    split_ifs <;> simp

def scatterMixPair (nv : ℕ) (cacheT : BTree RawWord) (lutT : BTree ℕ) (kxT tapT : BTree (BTree ℤ))
    (leftT : BTree (List ℤ)) (rVec : List ℤ) (a2 iw2 iv1 : ℕ) (t : BTree ℤ) : Option (BTree ℤ) :=
  let hqs := (List.range 10).map (fun a1 => dotList (BTree.get leftT (nv * a1 + iv1)) rVec)
  if hqs.all (· == 0) then some t else
  match strictOfList forceInt 0 4 hqs with
  | .dummy => none
  | .val hqT =>
    let bw := BTree.get cacheT iv1 ++ BTree.get cacheT iw2
    let v0 : ℤ := ((List.range 10).map (fun a1 => BTree.get (BTree.get kxT a1) a2 * BTree.get hqT a1)).sum
    let o1 := scatterZeroOrWord cacheT lutT bw v0 t
    (List.range (min 20 (2 * (a2 + 1)))).foldl (fun acc2 c => acc2.bind fun t2 =>
      let vy : ℤ := ((List.range (a2 + 1)).map (fun a1 =>
        BTree.get (BTree.get tapT (a2 - a1)) c * BTree.get hqT a1)).sum
      scatterZeroOrWord cacheT lutT (c :: bw) vy t2) o1

def scatterMix (nw nv : ℕ) (cacheT : BTree RawWord) (lutT : BTree ℕ) (kxT tapT : BTree (BTree ℤ))
    (leftT rightT : BTree (List ℤ)) : Option (BTree ℤ) :=
  (List.range (10 * nw)).foldl (fun acc g2 => acc.bind fun t =>
    let rVec := BTree.get rightT g2
    if rVec.all (· == 0) then some t else
    let a2 := g2 / nw
    let iw2 := g2 % nw
    (List.range nv).foldl (fun acc1 iv1 => acc1.bind fun t1 =>
      scatterMixPair nv cacheT lutT kxT tapT leftT rVec a2 iw2 iv1 t1) (some t)) (some (BTree.zero 11))

theorem scatterMixPair_spec (nv m : ℕ) {lutT : BTree ℕ} {kxT tapT : BTree (BTree ℤ)}
    {leftT : BTree (List ℤ)} {rVec : List ℤ} {a2 iw2 iv1 : ℕ} {t t' : BTree ℤ}
    (ha2 : a2 < 10) (hiv1 : iv1 < 2048) (hiw2 : iw2 < 2048)
    (hkx : ∀ a b : Fin 10, BTree.get (BTree.get kxT a.val) b.val = kxVal m a.val b.val)
    (htap : ∀ d : Fin 10, ∀ c : Fin 20, BTree.get (BTree.get tapT d.val) c.val = tapWt d.val c.val)
    (hwf : BTree.WF 11 t)
    (hs : scatterMixPair nv (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT kxT tapT leftT rVec a2 iw2 iv1 t = some t') :
    BTree.WF 11 t' ∧
    ∀ j : N4, BTree.get t' j.val = BTree.get t j.val +
      ((if index4 (cacheWord iv1 ++ cacheWord iw2) = j then
          ∑ a1 : Fin 10, kxVal m a1.val a2 * dotList (BTree.get leftT (nv * a1.val + iv1)) rVec else 0) +
       (∑ c : Fin 20, if index4 (c.val :: (cacheWord iv1 ++ cacheWord iw2)) = j then
          ∑ a1 : Fin 10, (if a1.val ≤ a2 then tapWt (a2 - a1.val) c.val * dotList (BTree.get leftT (nv * a1.val + iv1)) rVec else 0)
        else 0)) := by
  unfold scatterMixPair at hs
  set hqs := (List.range 10).map (fun a1 => dotList (BTree.get leftT (nv * a1 + iv1)) rVec)
  by_cases hqz : (hqs.all (· == 0)) = true
  · rw [if_pos hqz] at hs
    obtain rfl := Option.some.inj hs
    have hd0 (a1 : Fin 10) : dotList (BTree.get leftT (nv * a1.val + iv1)) rVec = 0 := by
      have hm : dotList (BTree.get leftT (nv * a1.val + iv1)) rVec ∈ hqs :=
        List.mem_map.mpr ⟨a1.val, List.mem_range.mpr a1.isLt, rfl⟩
      simpa using List.all_eq_true.mp hqz _ hm
    refine ⟨hwf, fun j => ?_⟩
    simp [hd0]
  · rw [if_neg hqz] at hs
    simp only [strictOfList_eq forceInt forceInt_eq] at hs
    set cacheT := BTree.ofList [] 11 Frontier580WordCache.cache.toList
    have hbw_eq : BTree.get cacheT iv1 ++ BTree.get cacheT iw2 = cacheWord iv1 ++ cacheWord iw2 := by
      have h1 : BTree.get cacheT iv1 = cacheWord iv1 := by
        rw [BTree.get_ofList [] 11 _ iv1 hiv1, Array.getElem?_toList]; rfl
      have h2 : BTree.get cacheT iw2 = cacheWord iw2 := by
        rw [BTree.get_ofList [] 11 _ iw2 hiw2, Array.getElem?_toList]; rfl
      rw [h1, h2]
    rw [hbw_eq] at hs
    set bw := cacheWord iv1 ++ cacheWord iw2
    set hqT : BTree ℤ := BTree.ofList 0 4 hqs
    have hhqGet (a1 : ℕ) (ha1 : a1 < 10) : BTree.get hqT a1 = dotList (BTree.get leftT (nv * a1 + iv1)) rVec := by
      rw [BTree.get_ofList 0 4 _ a1 (by omega)]
      simp [hqs, List.getElem?_map, List.getElem?_range ha1]
    set vy : ℕ → ℤ := fun c => ((List.range (a2 + 1)).map (fun a1 =>
      BTree.get (BTree.get tapT (a2 - a1)) c * BTree.get hqT a1)).sum
    obtain ⟨t1, ho1, hinner⟩ := foldl_range_tree (min 20 (2 * (a2 + 1)))
      (fun c t2 => scatterZeroOrWord cacheT lutT (c :: bw) (vy c) t2)
      (fun c j => if index4 (c :: bw) = j then vy c else 0)
      (fun c _ t2 t2' hwf2 hs2 => scatterZeroOrWord_spec hwf2 hs2)
      _ t' hs
    have hs0 := scatterZeroOrWord_spec hwf ho1
    obtain ⟨hwf', hget'⟩ := hinner hs0.1
    refine ⟨hwf', fun j => ?_⟩
    rw [hget' j, hs0.2 j, add_assoc]
    congr 1; congr 1
    · split_ifs
      · rw [list_range_sum]
        apply Finset.sum_congr rfl; intro a1 _
        rw [hkx a1 ⟨a2, ha2⟩, hhqGet a1.val a1.isLt]
      · rfl
    · rw [Fin.sum_univ_eq_sum_range (fun c =>
          if index4 (c :: bw) = j then
            ∑ a1 : Fin 10, (if a1.val ≤ a2 then tapWt (a2 - a1.val) c * dotList (BTree.get leftT (nv * a1.val + iv1)) rVec else 0)
          else 0)]
      have hsub : Finset.range (min 20 (2 * (a2 + 1))) ⊆ Finset.range 20 :=
        Finset.range_mono (Nat.min_le_left _ _)
      trans (∑ c ∈ Finset.range (min 20 (2 * (a2 + 1))),
          if index4 (c :: bw) = j then
            ∑ a1 : Fin 10, (if a1.val ≤ a2 then tapWt (a2 - a1.val) c * dotList (BTree.get leftT (nv * a1.val + iv1)) rVec else 0)
          else 0)
      · apply Finset.sum_congr rfl; intro c hc
        have hc20 : c < 20 := Finset.mem_range.mp (hsub hc)
        split_ifs
        · simp only [vy, list_range_sum]
          rw [Fin.sum_univ_eq_sum_range (fun a1 => BTree.get (BTree.get tapT (a2 - a1)) c * BTree.get hqT a1),
              Fin.sum_univ_eq_sum_range (fun a1 => if a1 ≤ a2 then tapWt (a2 - a1) c * dotList (BTree.get leftT (nv * a1 + iv1)) rVec else 0),
              ← Finset.sum_filter]
          have hfeq : (Finset.range 10).filter (fun a1 => a1 ≤ a2) = Finset.range (a2 + 1) := by
            ext a1; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfeq]
          apply Finset.sum_congr rfl; intro a1 ha1
          rw [htap ⟨a2 - a1, by omega⟩ ⟨c, hc20⟩, hhqGet a1 (by simp only [Finset.mem_range] at ha1; omega)]
        · rfl
      · refine Finset.sum_subset hsub ?_
        intro c hc20 hcnot
        simp only [Finset.mem_range, not_lt] at hc20 hcnot
        split_ifs
        · apply Finset.sum_eq_zero; intro a1 _
          split_ifs with hle
          · rw [tapWt_eq_zero_of_ge (by omega), zero_mul]
          · rfl
        · rfl

theorem scatterMix_spec {nw nv : ℕ} (hnw : 0 < nw) (hnw2 : nw ≤ 2048) (hnv2 : nv ≤ 2048) (m : ℕ) {lutT : BTree ℕ} {kxT tapT : BTree (BTree ℤ)}
    {leftT rightT : BTree (List ℤ)} {tFinal : BTree ℤ}
    (hkx : ∀ a b : Fin 10, BTree.get (BTree.get kxT a.val) b.val = kxVal m a.val b.val)
    (htap : ∀ d : Fin 10, ∀ c : Fin 20, BTree.get (BTree.get tapT d.val) c.val = tapWt d.val c.val)
    (hs : scatterMix nw nv (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT kxT tapT leftT rightT = some tFinal) :
    BTree.WF 11 tFinal ∧
    ∀ j : N4, BTree.get tFinal j.val =
      ∑ g2 : Fin (10 * nw), ∑ iv1 : Fin nv,
        let a2 := g2.val / nw
        let iw2 := g2.val % nw
        let bw := cacheWord iv1.val ++ cacheWord iw2
        let rVec := BTree.get rightT g2.val
        (if index4 bw = j then
          ∑ a1 : Fin 10, kxVal m a1.val a2 * dotList (BTree.get leftT (nv * a1.val + iv1.val)) rVec else 0) +
        (∑ c : Fin 20, if index4 (c.val :: bw) = j then
          ∑ a1 : Fin 10, (if a1.val ≤ a2 then tapWt (a2 - a1.val) c.val * dotList (BTree.get leftT (nv * a1.val + iv1.val)) rVec else 0)
         else 0) := by
  unfold scatterMix at hs
  set cacheT := BTree.ofList [] 11 Frontier580WordCache.cache.toList
  obtain ⟨t0, ho0, hfold⟩ := foldl_range_tree (10 * nw)
    (fun g2 t =>
      let rVec := BTree.get rightT g2
      if rVec.all (· == 0) then some t else
      (List.range nv).foldl (fun acc1 iv1 => acc1.bind fun t1 =>
        scatterMixPair nv cacheT lutT kxT tapT leftT rVec (g2 / nw) (g2 % nw) iv1 t1) (some t))
    (fun g2 j =>
      ∑ iv1 : Fin nv,
        let a2 := g2 / nw
        let iw2 := g2 % nw
        let bw := cacheWord iv1.val ++ cacheWord iw2
        let rVec := BTree.get rightT g2
        (if index4 bw = j then
          ∑ a1 : Fin 10, kxVal m a1.val a2 * dotList (BTree.get leftT (nv * a1.val + iv1.val)) rVec else 0) +
        (∑ c : Fin 20, if index4 (c.val :: bw) = j then
          ∑ a1 : Fin 10, (if a1.val ≤ a2 then tapWt (a2 - a1.val) c.val * dotList (BTree.get leftT (nv * a1.val + iv1.val)) rVec else 0)
         else 0))
    (fun g2 hg2 t t' hwf hst => by
      try dsimp only at hst ⊢
      set rVec := BTree.get rightT g2
      by_cases hz : (rVec.all (· == 0)) = true
      · rw [if_pos hz] at hst
        obtain rfl := Option.some.inj hst
        refine ⟨hwf, fun j => ?_⟩
        symm
        rw [add_eq_left]
        apply Finset.sum_eq_zero; intro iv1 _
        have hd0 (a1 : Fin 10) : dotList (BTree.get leftT (nv * a1.val + iv1.val)) rVec = 0 :=
          dotList_all_zero_right _ _ hz
        simp [hd0]
      · rw [if_neg hz] at hst
        have ha2 : g2 / nw < 10 := (Nat.div_lt_iff_lt_mul hnw).mpr (by linarith)
        obtain ⟨ti, hoi, hnv'⟩ := foldl_range_tree nv
          (fun iv1 t1 => scatterMixPair nv cacheT lutT kxT tapT leftT rVec (g2 / nw) (g2 % nw) iv1 t1)
          (fun iv1 j =>
            let a2 := g2 / nw
            let iw2 := g2 % nw
            let bw := cacheWord iv1 ++ cacheWord iw2
            (if index4 bw = j then
              ∑ a1 : Fin 10, kxVal m a1.val a2 * dotList (BTree.get leftT (nv * a1.val + iv1)) rVec else 0) +
            (∑ c : Fin 20, if index4 (c.val :: bw) = j then
              ∑ a1 : Fin 10, (if a1.val ≤ a2 then tapWt (a2 - a1.val) c.val * dotList (BTree.get leftT (nv * a1.val + iv1)) rVec else 0)
             else 0))
          (fun iv1 hiv1 t1 t1' hwf1 hs1 =>
            scatterMixPair_spec nv m ha2 (by omega) (lt_of_lt_of_le (Nat.mod_lt _ hnw) hnw2) hkx htap hwf1 hs1)
          (some t) t' hst
        obtain rfl := Option.some.inj hoi
        obtain ⟨hwf', hget'⟩ := hnv' hwf
        exact ⟨hwf', fun j => by rw [hget' j, Finset.sum_range]⟩)
    (some (BTree.zero 11)) tFinal hs
  obtain rfl := Option.some.inj ho0
  obtain ⟨hwfFin, hgetFin⟩ := hfold (BTree.wf_zero 11)
  refine ⟨hwfFin, fun j => ?_⟩
  rw [hgetFin j, BTree.get_zero, zero_add, Finset.sum_range]

def checkPptMix (nw nv m : ℕ) (cs : List (ℕ × Pair)) (u : Frontier580.Rows) (colArr : Array ℤ) : Bool :=
  match strictOfList forceListNat [] 11 Frontier580WordCache.cache.toList,
        strictBuildLutTree,
        strictOfList forceInt 0 11 xVec.toList with
  | .val cacheT, .val lutT, .val xVecT =>
    match buildMixInfos nw nv cacheT lutT xVecT cs with
    | none => false
    | some infos =>
      let cols := infos.length
      let uRows := u.toList.map Array.toList
      if !(decide (cols < 2048 ∧ 10 * nw ≤ 2048 ∧ 10 * nv ≤ 2048) && uRows.all (fun r => decide (r.length = cols))) then false
      else
        let rank := uRows.length
        match strictOfList forcePptInfo pptInfoDflt 11 infos,
              strictOfList forceListInt [] 11 (transposeL cols uRows),
              strictOfList forceBTreeInt (BTree.zero 4) 4 ((kxTab6 m).toList.map (fun r => BTree.ofList 0 4 r.toList)),
              strictOfList forceBTreeInt (BTree.zero 5) 4 (tapTab.toList.map (fun r => BTree.ofList 0 5 r.toList)) with
        | .val infoT, .val uColT, .val kxT, .val tapT =>
          match strictOfList forceListInt [] 11 ((List.range (10 * nv)).map (buildMixLeftVec nv cols rank infoT uColT)),
                strictOfList forceListInt [] 11 ((List.range (10 * nw)).map (buildMixRightVec nw cols rank infoT uColT)) with
          | .val leftT, .val rightT =>
            match scatterMix nw nv cacheT lutT kxT tapT leftT rightT with
            | none => false
            | some accFinal =>
              decide (colArr.toList = (List.range 580).map (fun j => BTree.get accFinal j))
          | _, _ => false
        | _, _, _, _ => false
  | _, _, _ => false

theorem ppt_mix_sound {nw nv : ℕ} (hnw : 0 < nw) (hnv : 0 < nv)
    (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 5)
    (csOrig csFast : List (ℕ × Pair)) (hcs : csOrig = csFast)
    (hperm : ∀ p ∈ csOrig, ∀ q ∈ csOrig, ∀ t ∈ pairTerms m p q, permitted4 t.2)
    (u : Frontier580.Rows) (colArr : Array ℤ)
    (hOk : checkPptMix nw nv m csFast u colArr = true)
    (v : IntBank4) (j : N4) :
    packBank4 xField (iexpand4 csOrig u (pairTerms m) v) j = packBank4 xField v j + item colArr j.val := by
  unfold checkPptMix at hOk
  rw [strictOfList_eq forceListNat forceListNat_eq,
      strictBuildLutTree_eq,
      strictOfList_eq forceInt forceInt_eq] at hOk
  try dsimp only at hOk
  set cacheT := BTree.ofList [] 11 Frontier580WordCache.cache.toList
  generalize buildLutTree = lutT at hOk
  set xVecT := BTree.ofList 0 11 xVec.toList
  cases hInfoOpt : buildMixInfos nw nv cacheT lutT xVecT csFast with
  | none => rw [hInfoOpt] at hOk; cases hOk
  | some infos =>
    rw [hInfoOpt] at hOk
    try dsimp only at hOk
    obtain ⟨hILen, hIGet⟩ := buildMixInfos_spec csFast infos hInfoOpt
    set cols := infos.length
    set uRows := u.toList.map Array.toList
    by_cases hRect : (decide (cols < 2048 ∧ 10 * nw ≤ 2048 ∧ 10 * nv ≤ 2048) &&
        uRows.all (fun r => decide (r.length = cols))) = true
    · rw [hRect] at hOk
      try dsimp only at hOk
      rw [if_neg (by decide)] at hOk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hRect
      obtain ⟨⟨hCols2048, hnw2048, hnv2048⟩, hRowLen⟩ := hRect
      set rank := uRows.length
      have hRankEq : rank = u.size := by simp [rank, uRows]
      rw [strictOfList_eq forcePptInfo forcePptInfo_eq,
          strictOfList_eq forceListInt forceListInt_eq,
          strictOfList_eq forceBTreeInt forceBTreeInt_eq,
          strictOfList_eq forceBTreeInt forceBTreeInt_eq] at hOk
      try dsimp only at hOk
      rw [strictOfList_eq forceListInt forceListInt_eq,
          strictOfList_eq forceListInt forceListInt_eq] at hOk
      try dsimp only at hOk
      set infoT := BTree.ofList pptInfoDflt 11 infos
      set uColT := BTree.ofList [] 11 (transposeL cols uRows)
      set leftT := BTree.ofList [] 11 ((List.range (10 * nv)).map (buildMixLeftVec nv cols rank infoT uColT))
      set rightT := BTree.ofList [] 11 ((List.range (10 * nw)).map (buildMixRightVec nw cols rank infoT uColT))
      have hkx_eq := kxT6_eq m hm
      have htap_eq := tapT_eq
      generalize BTree.ofList (BTree.zero 4) 4 ((kxTab6 m).toList.map (fun r => BTree.ofList 0 4 r.toList)) = kxT at hOk hkx_eq
      generalize BTree.ofList (BTree.zero 5) 4 (tapTab.toList.map (fun r => BTree.ofList 0 5 r.toList)) = tapT at hOk htap_eq
      cases hSc : scatterMix nw nv cacheT lutT kxT tapT leftT rightT with
      | none => rw [hSc] at hOk; cases hOk
      | some accFinal =>
        simp only [hSc, decide_eq_true_eq] at hOk
        have hColItem : item colArr j.val = BTree.get accFinal j.val := by
          have hget := congrArg (fun l : List ℤ => (l[j.val]?).getD 0) hOk
          simp only [List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
            Array.getElem?_toList] at hget
          simpa [item] using hget
        rw [hColItem]
        obtain ⟨_, hGetSc⟩ := scatterMix_spec hnw (by omega) (by omega) m hkx_eq htap_eq hSc
        rw [hGetSc j]
        have hInfoSpec (p : Fin cols) :
            let c := csFast[p.val]'(by omega)
            let inf := BTree.get infoT p.val
            c.1 < 10 ∧ inf.1 = c.1 ∧
            inf.2.1 < nw ∧ cacheWord inf.2.1 = c.2.1 ∧
            inf.2.2.1 < nv ∧ cacheWord inf.2.2.1 = c.2.2 ∧
            inf.2.2.2.1 = mon xField c.2.1 ∧ inf.2.2.2.2 = mon xField c.2.2 := by
          have hs := hIGet p.val (by omega)
          have hAt : BTree.get infoT p.val = (infos[p.val]?).getD pptInfoDflt :=
            BTree.get_ofList pptInfoDflt 11 infos p.val (by omega)
          try dsimp only at hs ⊢
          rw [hAt]
          exact hs
        have hTlen : (transposeL cols uRows).length = cols := transposeL_length cols uRows hRowLen
        have huColLen (p : ℕ) (hp : p < cols) : (BTree.get uColT p).length = rank := by
          have hpT : p < (transposeL cols uRows).length := by omega
          rw [BTree.get_ofList [] 11 _ p (by omega), List.getElem?_eq_getElem hpT, Option.getD_some]
          exact transposeL_mem_length cols uRows hRowLen _ (List.getElem_mem hpT)
        have huColGet (p : Fin cols) (r : Fin rank) :
            ((BTree.get uColT p.val)[r.val]?).getD 0 = coord u r.val p.val := by
          have hpT : p.val < (transposeL cols uRows).length := by omega
          rw [BTree.get_ofList [] 11 _ p.val (by omega), List.getElem?_eq_getElem hpT, Option.getD_some]
          have htd := transposeL_getD cols uRows hRowLen r.val p.val
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpT, Option.getD_some] at htd
          rw [htd]
          have hr' : r.val < u.toList.length := by simpa [rank, uRows] using r.isLt
          have hrSz : r.val < u.size := by omega
          simp [uRows, List.getElem?_map, List.getElem?_eq_getElem hr', Array.getElem?_eq_getElem hrSz, coord, Array.getElem?_toList]
        let aOf (p : Fin cols) : Fin 10 := ⟨(BTree.get infoT p.val).1, by have hs := hInfoSpec p; exact hs.2.1 ▸ hs.1⟩
        let wcOf (p : Fin cols) : Fin nw := ⟨(BTree.get infoT p.val).2.1, (hInfoSpec p).2.2.1⟩
        let vcOf (p : Fin cols) : Fin nv := ⟨(BTree.get infoT p.val).2.2.1, (hInfoSpec p).2.2.2.2.1⟩
        have hLeftSpec (g1 : Fin (10 * nv)) :
            (BTree.get leftT g1.val).length = rank ∧
            ∀ r : Fin rank, ((BTree.get leftT g1.val)[r.val]?).getD 0 =
              ∑ p : Fin cols,
                if nv * (aOf p).val + (vcOf p).val = g1.val then
                  coord u r.val p.val * mon xField (cacheWord (wcOf p).val) else 0 := by
          rw [BTree.get_ofList [] 11 _ g1.val (by omega), List.getElem?_map, List.getElem?_range g1.isLt,
            Option.map_some, Option.getD_some]
          obtain ⟨hl, hg⟩ := buildMixLeftVec_spec nv cols rank infoT uColT huColLen g1.val
          refine ⟨hl, fun r => ?_⟩
          rw [hg r.val r.isLt, Finset.sum_range]
          apply Finset.sum_congr rfl; intro p _
          have hs := hInfoSpec p
          dsimp only [aOf, wcOf, vcOf] at hs ⊢
          split_ifs
          · rw [huColGet p r, hs.2.2.2.2.2.2.1, ← hs.2.2.2.1]
          · rfl
        have hRightSpec (g2 : Fin (10 * nw)) :
            (BTree.get rightT g2.val).length = rank ∧
            ∀ r : Fin rank, ((BTree.get rightT g2.val)[r.val]?).getD 0 =
              ∑ q : Fin cols,
                if nw * (aOf q).val + (wcOf q).val = g2.val then
                  coord u r.val q.val * mon xField (cacheWord (vcOf q).val) else 0 := by
          rw [BTree.get_ofList [] 11 _ g2.val (by omega), List.getElem?_map, List.getElem?_range g2.isLt,
            Option.map_some, Option.getD_some]
          obtain ⟨hl, hg⟩ := buildMixRightVec_spec nw cols rank infoT uColT huColLen g2.val
          refine ⟨hl, fun r => ?_⟩
          rw [hg r.val r.isLt, Finset.sum_range]
          apply Finset.sum_congr rfl; intro q _
          have hs := hInfoSpec q
          dsimp only [aOf, wcOf, vcOf] at hs ⊢
          split_ifs
          · rw [huColGet q r, hs.2.2.2.2.2.2.2, ← hs.2.2.2.2.2.1]
          · rfl
        let H (g1 : Fin (10 * nv)) (g2 : Fin (10 * nw)) : ℤ := dotList (BTree.get leftT g1.val) (BTree.get rightT g2.val)
        have hHExp (g1 : Fin (10 * nv)) (g2 : Fin (10 * nw)) :
            H g1 g2 =
              ∑ p : Fin cols, ∑ q : Fin cols,
                if (nv * (aOf p).val + (vcOf p).val = g1.val) ∧
                   (nw * (aOf q).val + (wcOf q).val = g2.val) then
                  intGram u p.val q.val * (mon xField (cacheWord (wcOf p).val) * mon xField (cacheWord (vcOf q).val))
                else 0 := by
          dsimp only [H]
          rw [dotList_eq_sum _ _ rank (hLeftSpec g1).1 (hRightSpec g2).1]
          simp_rw [(hLeftSpec g1).2, (hRightSpec g2).2, Finset.sum_mul]
          trans (∑ r : Fin rank, ∑ p : Fin cols, ∑ q : Fin cols,
              (if nv * (aOf p).val + (vcOf p).val = g1.val then
                coord u r.val p.val * mon xField (cacheWord (wcOf p).val) else 0) *
              (if nw * (aOf q).val + (wcOf q).val = g2.val then
                coord u r.val q.val * mon xField (cacheWord (vcOf q).val) else 0))
          · apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro p _
            rw [Finset.mul_sum]
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q _
          by_cases hp1 : nv * (aOf p).val + (vcOf p).val = g1.val <;>
            by_cases hq2 : nw * (aOf q).val + (wcOf q).val = g2.val
          · simp only [hp1, hq2, and_self, ite_true]
            have hgr : intGram u p.val q.val = ∑ r : Fin rank, coord u r.val p.val * coord u r.val q.val := by
              rw [gram_int, ← Fin.sum_congr' _ hRankEq.symm]; rfl
            rw [hgr, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro r _; ring
          · simp [hp1, hq2]
          · simp [hp1, hq2]
          · simp [hp1, hq2]
        rw [packBank4_iexpand csOrig u (pairTerms m) hperm v xField j]
        apply congrArg (packBank4 xField v j + ·)
        have hcsLen : csOrig.length = cols := by rw [hcs, hILen]
        let eLen : Fin cols ≃ Fin csOrig.length := finCongr hcsLen.symm
        rw [← Equiv.sum_comp eLen]
        simp_rw [← Equiv.sum_comp eLen]
        have hColEq (p : Fin cols) :
            csOrig.get (eLen p) = ((aOf p).val, (cacheWord (wcOf p).val, cacheWord (vcOf p).val)) := by
          have hs := hInfoSpec p
          have hq : csOrig[p.val]? = csFast[p.val]? := by rw [hcs]
          have hp1 : p.val < csOrig.length := by omega
          have hp2 : p.val < csFast.length := by omega
          rw [List.getElem?_eq_getElem hp1, List.getElem?_eq_getElem hp2] at hq
          have he := Option.some.inj hq
          rcases hc : csFast[p.val]'hp2 with ⟨ca, ⟨cw, cv⟩⟩
          rw [hc] at hs he
          have hev : (eLen p).val = p.val := rfl
          simp only [List.get_eq_getElem, hev, he]
          dsimp only [aOf, wcOf, vcOf]
          rw [hs.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1]
        trans (∑ p : Fin cols, ∑ q : Fin cols,
            pptPairTerm m (intGram u p.val q.val)
              ((aOf p).val, (cacheWord (wcOf p).val, cacheWord (vcOf p).val))
              ((aOf q).val, (cacheWord (wcOf q).val, cacheWord (vcOf q).val)) j)
        · apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
          have hpv : (eLen p).val = p.val := rfl
          have hqv : (eLen q).val = q.val := rfl
          rw [hpv, hqv, hColEq p, hColEq q]; rfl
        · rw [mix_grouped_eq hnw hnv m (fun p q => intGram u p.val q.val) aOf wcOf vcOf H hHExp j]
          apply Finset.sum_congr rfl; intro g2 _
          exact sum_mix_g1_split hnv m H g2 j
    · have hRectF : (decide (cols < 2048 ∧ 10 * nw ≤ 2048 ∧ 10 * nv ≤ 2048) &&
          uRows.all (fun r => decide (r.length = cols))) = false :=
        Bool.eq_false_iff.mpr hRect
      rw [hRectF] at hOk
      simp only [Bool.not_false, ite_true] at hOk
      cases hOk

theorem ppt6_direct_sound (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 5) (B : ℕ) (u : Frontier580.Rows)
    (colArr : Array ℤ) (hOk : checkPptMix 21 21 m (pptCols B) u colArr = true)
    (v : IntBank4) (j : N4) :
    packBank4 xField (iscatter6 m v (.b5 (.ppt B u))) j = packBank4 xField v j + item colArr j.val :=
  ppt_mix_sound (by decide) (by decide) m hm (pptColumns B) (pptCols B) (pptColumns_eq B)
    (fun _ ha _ hb _ ht => ppt_permitted ha hb m ht) u colArr hOk v j

theorem ppt21_direct_sound (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 5) (B : ℕ) (u : Frontier580.Rows)
    (colArr : Array ℤ) (hOk : checkPptMix 116 21 m (ppt21Cols B) u colArr = true)
    (v : IntBank4) (j : N4) :
    packBank4 xField (iscatter6 m v (.ppt21 B u)) j = packBank4 xField v j + item colArr j.val :=
  ppt_mix_sound (by decide) (by decide) m hm (ppt21Columns B) (ppt21Cols B) (ppt21Columns_eq B)
    (fun _ ha _ hb _ ht => ppt21_permitted ha hb m ht) u colArr hOk v j

theorem ppt12_direct_sound (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 5) (B : ℕ) (u : Frontier580.Rows)
    (colArr : Array ℤ) (hOk : checkPptMix 21 116 m (ppt12Cols B) u colArr = true)
    (v : IntBank4) (j : N4) :
    packBank4 xField (iscatter6 m v (.ppt12 B u)) j = packBank4 xField v j + item colArr j.val :=
  ppt_mix_sound (by decide) (by decide) m hm (ppt12Columns B) (ppt12Cols B) (ppt12Columns_eq B)
    (fun _ ha _ hb _ ht => ppt12_permitted ha hb m ht) u colArr hOk v j

#print axioms Frontier580.symInt6_eq
#print axioms Frontier580Structural.icell4_sym_ints6
#print axioms ppt21_direct_sound
#print axioms ppt12_direct_sound
end DistinctPriceBlock6
