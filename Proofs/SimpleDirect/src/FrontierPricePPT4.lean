/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Mixed-orientation PPTFHLF integer bank assembly (`iscatter5`, `ints5`), exact rational
   bridge (`symInt5_eq`), symmetry & L1 entrywise bound (`icell4_abs_ppt`), grouped
   `(bin, 1-letter)` strict radix-tree checker (`checkPptDirect`, `ppt_direct_sound`),
   and zero-witness elaborator command `frontier_ppt4_block`. -/
import FrontierPriceLF4
import PositivePartialTranspose

/-! ### 1. `Block5` integer assembly and rational bridge (`namespace Frontier580`) -/

namespace Frontier580
open FrontierWords
open Frontier318 (RawWord Pair Term Column lfTerms cutTerms kernelTerms)
set_option maxRecDepth 100000

def iscatter5 (m : ℕ) (x : IntBank4) : Block5 → IntBank4
  | .std b => iscatter4 m x b
  | .ppt B u => iexpand4 (pptColumns B) u (pairTerms m) x

def ints5 (m : ℕ) (bs : List Block5) : IntBank4 :=
  bs.foldl (iscatter5 m) izero4

theorem integral_ppt4 (m : ℕ) (hm : m < 3) {B : ℕ} (p q : ℕ × Pair)
    (hp : p ∈ pptColumns B) (hq : q ∈ pptColumns B) (t : Term) (ht : t ∈ pairTerms m p q) :
    integralTerm t := by
  have h := List.all_eq_true.mp checkKernel_ok m (List.mem_range.mpr hm)
  have h' := List.all_eq_true.mp h p.1 (List.mem_range.mpr (ppt_bound hp).1)
  have h'' := List.all_eq_true.mp h' q.1 (List.mem_range.mpr (ppt_bound hq).1)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
  exact of_decide_eq_true (List.all_eq_true.mp h'' k hk)

theorem scatter_agrees5 {D : ℕ} (hD : 0 < D) (m : ℕ) (hm : m < 3) (b : Block5)
    {x : Bank4} {v : IntBank4} (hr : agrees4 D x v) :
    agrees4 D (scatter5 D m x b) (iscatter5 m v b) := by
  cases b with
  | std b => exact scatter_agrees4 hD m hm b hr
  | ppt B u => exact expand_agrees4 hD _ _ _ (fun i hi j hj => integral_ppt4 m hm i j hi hj) hr

theorem assemble_agrees5 {D : ℕ} (hD : 0 < D) (m : ℕ) (hm : m < 3) (bs : List Block5) :
    agrees4 D (assemble5 D m bs) (ints5 m bs) :=
  paired_fold (agrees4 D) _ _ _ _ _ (izero_agrees4 D) (fun _ _ h b _ => scatter_agrees5 hD m hm b h)

theorem symInt5_eq {D : ℕ} (hD : 0 < D) (m : ℕ) (hm : m < 3) (bs : List Block5) (i j : N4) :
    (symInt4 (ints5 m bs) i j : ℚ) = (denom4 D : ℚ) * symmBank4 (assemble5 D m bs) i j := by
  have h := assemble_agrees5 hD m hm bs
  change ((icell4 (ints5 m bs) i j + icell4 (ints5 m bs) j i : ℤ) : ℚ) =
    (denom4 D : ℚ) * ((atCell4 (assemble5 D m bs) i j + atCell4 (assemble5 D m bs) j i) / 2)
  push_cast
  linear_combination -(h i j) / 2 - (h j i) / 2

end Frontier580

/-! ### 2. Symmetry and entrywise L1 bound for `Block5` (`namespace Frontier580Structural`) -/

namespace Frontier580Structural
open Frontier580 Frontier580Character FrontierWords BigOperators
open Frontier318 (RawWord Pair Term Column sorted plusPair swap normal wordPair lfTerms cutTerms kernelTerms)
set_option maxRecDepth 100000

private theorem kernel_swap_sum5 (m a b : ℕ) (f : Term → ℤ) :
    ((kernelTerms m b a).map f).sum =
      ((kernelTerms m a b).map (fun t => f (t.1, swap t.2))).sum := by
  simp only [kernelTerms, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_map, Function.comp_def, swap, add_zero]
  have heq : (b = a) ↔ (a = b) := eq_comm
  simp only [heq]
  ring

private theorem ppt_swap_term (t : Term) (p q : ℕ × Pair) (i j : N4) :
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

theorem icell4_sym_iscatter5 (m : ℕ) (v : IntBank4) (b : Block5)
    (hv : ∀ i j, icell4 v j i = icell4 v i j) (i j : N4) :
    icell4 (iscatter5 m v b) j i = icell4 (iscatter5 m v b) i j := by
  cases b with
  | std b4 => exact icell4_sym_iscatter m v b4 hv i j
  | ppt B u =>
    simp only [iscatter5, icell4_iexpand, hv i j]
    apply congrArg (icell4 v i j + ·)
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    rw [intGram_sym]
    apply congrArg (intGram u p.val q.val * ·)
    simp only [pairTerms, List.map_map, Function.comp_def]
    rw [kernel_swap_sum5 m ((pptColumns B).get p).1 ((pptColumns B).get q).1]
    apply congrArg List.sum
    apply List.map_congr_left; intro t _
    rcases t with ⟨wt, ⟨a, b⟩⟩
    exact ppt_swap_term (wt, (b, a)) ((pptColumns B).get p) ((pptColumns B).get q) i j

theorem icell4_sym_ints5 (m : ℕ) (bs : List Block5) (i j : N4) :
    icell4 (ints5 m bs) j i = icell4 (ints5 m bs) i j := by
  have h : ∀ (l : List Block5) (v : IntBank4), (∀ a b, icell4 v b a = icell4 v a b) →
      ∀ a b, icell4 (l.foldl (iscatter5 m) v) b a = icell4 (l.foldl (iscatter5 m) v) a b := by
    intro l
    induction l with
    | nil => intro v hv a b; exact hv a b
    | cons b bs ih =>
      intro v hv a b'
      exact ih (iscatter5 m v b) (icell4_sym_iscatter5 m v b hv) a b'
  exact h bs izero4 (fun a b => by simp [icell4_izero]) i j

theorem symInt4_ints5 (m : ℕ) (bs : List Block5) (i j : N4) :
    symInt4 (ints5 m bs) i j = 2 * icell4 (ints5 m bs) i j := by
  unfold symInt4
  rw [icell4_sym_ints5]
  ring

theorem icell4_abs_ppt (m : ℕ) (hm : m < 3) (B : ℕ) (u : Rows) (v : IntBank4) (i j : N4) :
    |icell4 (iscatter5 m v (.ppt B u)) i j| ≤ |icell4 v i j| + rowL1Sq u (pptColumns B).length * (2 ^ 56) := by
  apply icell4_abs_iexpand _ _ _ _ _ (by positivity)
  intro a ha b hb
  have ha' := (ppt_bound ha).1
  have hb' := (ppt_bound hb).1
  have h0 := List.all_eq_true.mp maxLFWeight_ok m (List.mem_range.mpr hm)
  have h1 := List.all_eq_true.mp h0 a.1 (List.mem_range.mpr ha')
  have h2 := List.all_eq_true.mp h1 b.1 (List.mem_range.mpr hb')
  simpa only [pairTerms, List.map_map, Function.comp_def] using of_decide_eq_true h2

end Frontier580Structural

/-! ### 3. Grouped `(bin, 1-letter)` strict radix-tree PPTFHLF checker (`namespace FrontierPricePPT4`) -/

namespace FrontierPricePPT4
open Lean Elab Command Meta
open Frontier580 Frontier580Character Frontier580Structural FrontierPriceVB4 FrontierPriceLF4 FrontierWords BigOperators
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

def pptCols (B : ℕ) : List (ℕ × Pair) := (List.range 10).flatMap (fun a =>
  let ws := (Frontier580WordCache.cache.toList.take 318).filter (fun (w : RawWord) =>
    decide (w.length ≤ 1 ∧ FrontierWords.cost w ≤ min (9 - a) B))
  let vs := (Frontier580WordCache.cache.toList.take 318).filter (fun (v : RawWord) =>
    decide (v.length ≤ 1 ∧ FrontierWords.cost v ≤ min a (10 - B)))
  ws.flatMap (fun w => vs.map (fun v => (a, (w, v)))))

theorem pptColumns_eq (B : ℕ) : pptColumns B = pptCols B := by
  unfold pptColumns pptCols
  rw [Frontier580WordCache.linked, words4_take]

def word1Code : RawWord → Option ℕ
  | [] => some 0
  | [c] => if decide (c < 20) then some (c + 1) else none
  | _ => none

def code1Word (k : ℕ) : RawWord :=
  if k = 0 then [] else [k - 1]

theorem word1Code_spec {w : RawWord} {k : ℕ} (h : word1Code w = some k) :
    k < 21 ∧ code1Word k = w := by
  cases w with
  | nil =>
    simp only [word1Code, Option.some.injEq] at h
    subst h
    simp [code1Word]
  | cons c rest =>
    cases rest with
    | nil =>
      simp only [word1Code] at h
      split_ifs at h with hc
      obtain rfl := Option.some.inj h
      have hc' : c < 20 := of_decide_eq_true hc
      refine ⟨by omega, by simp [code1Word]⟩
    | cons _ _ => simp [word1Code] at h

def xCode1 (xLetT : BTree ℤ) (k : ℕ) : ℤ :=
  if k = 0 then 1 else BTree.get xLetT (k - 1)

theorem xCode1_spec {k : ℕ} (hk : k < 21) :
    xCode1 (BTree.ofList 0 5 xLet.toList) k = mon xField (code1Word k) := by
  unfold xCode1 code1Word
  by_cases hk0 : k = 0
  · subst hk0; simp [mon]
  · simp only [hk0, ite_false]
    have hc : k - 1 < 20 := by omega
    rw [BTree.get_ofList 0 5 _ (k - 1) (by omega), Array.getElem?_toList]
    simpa [item, mon] using xLet_eq (k - 1) hc

abbrev PptInfo := ℕ × ℕ × ℕ × ℤ × ℤ

def pptInfoDflt : PptInfo := (0, 0, 0, 0, 0)

def forcePptInfo : PptInfo → Strict PptInfo
  | (a, wc, vc, xw, xv) =>
    match forceNat a, forceNat wc, forceNat vc, forceInt xw, forceInt xv with
    | .val a', .val wc', .val vc', .val xw', .val xv' => .val (a', wc', vc', xw', xv')
    | _, _, _, _, _ => .dummy

theorem forcePptInfo_eq (p : PptInfo) : forcePptInfo p = .val p := by
  rcases p with ⟨a, wc, vc, xw, xv⟩
  simp [forcePptInfo, forceNat_eq, forceInt_eq]

def buildPptInfos (xLetT : BTree ℤ) : List (ℕ × Pair) → Option (List PptInfo)
  | [] => some []
  | c :: cs =>
    if decide (c.1 < 10) then
      match word1Code c.2.1, word1Code c.2.2, buildPptInfos xLetT cs with
      | some wc, some vc, some rest =>
        match forcePptInfo (c.1, wc, vc, xCode1 xLetT wc, xCode1 xLetT vc) with
        | .val inf => some (inf :: rest)
        | .dummy => none
      | _, _, _ => none
    else none

theorem buildPptInfos_spec :
    ∀ (cs : List (ℕ × Pair)) (infos : List PptInfo),
      buildPptInfos (BTree.ofList 0 5 xLet.toList) cs = some infos →
      infos.length = cs.length ∧
      ∀ (p : ℕ) (hp : p < cs.length),
        let c := cs[p]'hp
        let inf := (infos[p]?).getD pptInfoDflt
        c.1 < 10 ∧ inf.1 = c.1 ∧
        inf.2.1 < 21 ∧ code1Word inf.2.1 = c.2.1 ∧
        inf.2.2.1 < 21 ∧ code1Word inf.2.2.1 = c.2.2 ∧
        inf.2.2.2.1 = mon xField c.2.1 ∧ inf.2.2.2.2 = mon xField c.2.2 := by
  intro cs
  induction cs with
  | nil =>
    intro infos h
    simp only [buildPptInfos, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hp => by simp at hp⟩
  | cons c cs ih =>
    intro infos h
    unfold buildPptInfos at h
    split_ifs at h with hbin
    cases hw : word1Code c.2.1 <;> cases hv : word1Code c.2.2 <;>
      cases hr : buildPptInfos (BTree.ofList 0 5 xLet.toList) cs <;>
      simp [hw, hv, hr] at h
    rename_i wc vc rest
    rw [forcePptInfo_eq] at h
    try dsimp only at h
    obtain rfl := Option.some.inj h
    have hbin' : c.1 < 10 := of_decide_eq_true hbin
    obtain ⟨hwc21, hwcEq⟩ := word1Code_spec hw
    obtain ⟨hvc21, hvcEq⟩ := word1Code_spec hv
    have hxw : xCode1 (BTree.ofList 0 5 xLet.toList) wc = mon xField c.2.1 := by
      rw [xCode1_spec hwc21, hwcEq]
    have hxv : xCode1 (BTree.ofList 0 5 xLet.toList) vc = mon xField c.2.2 := by
      rw [xCode1_spec hvc21, hvcEq]
    obtain ⟨hlen, hrest⟩ := ih rest hr
    refine ⟨by simp [hlen], fun p hp => ?_⟩
    cases p with
    | zero =>
      simp [List.getElem_cons_zero, hbin', hwc21, hwcEq, hvc21, hvcEq, hxw, hxv]
    | succ p' =>
      simpa only [List.getElem_cons_succ, List.getElem?_cons_succ] using hrest p' (by simpa using hp)

/-! ### 4. Kernel splitting and grouped algebraic factorization -/

theorem ppt_kernel_split (m : ℕ) (cp cq : ℕ × Pair) (hq : cq.1 < 10) (j : N4) :
    ((pairTerms m cp cq).map (fun t => if index4 t.2.2 = j then intWeight t.1 * mon xField t.2.1 else 0)).sum =
      (mon xField cp.2.1 * mon xField cq.2.2) *
      ((if index4 (cp.2.2 ++ cq.2.1) = j then kxVal m cp.1 cq.1 else 0) +
       (if cp.1 ≤ cq.1 then
         ∑ c : Fin 20, if index4 (c.val :: (cp.2.2 ++ cq.2.1)) = j then
           tapWt (cq.1 - cp.1) c.val else 0
        else 0)) := by
  simp only [pairTerms, kernelTerms, Nat.cast_ofNat, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, List.map_map, Function.comp_def]
  have hwp : plusPair cp.2 (swap cq.2) = (cp.2.1 ++ cq.2.2, cp.2.2 ++ cq.2.1) := by
    simp [plusPair, swap]
  rw [hwp]
  set wL := cp.2.1 ++ cq.2.2
  set wR := cp.2.2 ++ cq.2.1
  have hmonL : mon xField wL = mon xField cp.2.1 * mon xField cq.2.2 := by
    simp [wL, mon_append]
  have h1 : (if index4 (plusPair ([], []) (wL, wR)).2 = j then
      intWeight ((if cp.1 = cq.1 then (10 : ℚ) / FrontierWords.psi else 0) - (m : ℚ)) * mon xField (plusPair ([], []) (wL, wR)).1 else 0) +
      ((directed cp.1 cq.1).map (fun t =>
        if index4 (plusPair t.2 (wL, wR)).2 = j then intWeight t.1 * mon xField (plusPair t.2 (wL, wR)).1 else 0)).sum =
      (mon xField cp.2.1 * mon xField cq.2.2) * (if index4 wR = j then kxVal m cp.1 cq.1 else 0) := by
    have hdir : ((directed cp.1 cq.1).map (fun t =>
        if index4 (plusPair t.2 (wL, wR)).2 = j then intWeight t.1 * mon xField (plusPair t.2 (wL, wR)).1 else 0)).sum =
        if index4 wR = j then ((directed cp.1 cq.1).map (fun t => intWeight t.1 * mon xField t.2.1)).sum * mon xField wL else 0 := by
      unfold directed
      split_ifs with hle hj
      · simp only [List.map_map, Function.comp_def, plusPair, List.nil_append, hj, ite_true, mon_append]
        induction (taps (cp.1 - cq.1)) with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_mul, mul_assoc] at ih ⊢; rw [ih]
      · simp only [List.map_map, Function.comp_def, plusPair, List.nil_append, hj, ite_false]
        simp
      · simp
      · simp
    rw [hdir]
    simp only [plusPair, List.nil_append, kxVal, hmonL]
    by_cases h : index4 wR = j
    · simp only [h, ite_true]; ring
    · simp only [h, ite_false, add_zero, mul_zero]
  rw [h1, mul_add]
  congr 1
  unfold directed
  split_ifs with hle
  · simp only [List.map_map, Function.comp_def, swap, plusPair, List.nil_append, List.cons_append]
    have htap := taps_sum_by_letter (cq.1 - cp.1) (by omega)
      (fun c => if index4 (c :: wR) = j then mon xField wL else 0)
    have hl : ((taps (cq.1 - cp.1)).map (fun x =>
        if index4 (x.1 :: wR) = j then intWeight x.2 * mon xField wL else 0)).sum =
        ((taps (cq.1 - cp.1)).map (fun x =>
          intWeight x.2 * (if index4 (x.1 :: wR) = j then mon xField wL else 0))).sum := by
      congr 1; apply List.map_congr_left; intro x _; split_ifs <;> ring
    refine hl.trans (htap.trans ?_)
    rw [Finset.mul_sum, hmonL]
    apply Finset.sum_congr rfl; intro c _; split_ifs <;> ring
  · simp

def pptPairTerm (m : ℕ) (g : ℤ) (cp cq : ℕ × Pair) (j : N4) : ℤ :=
  g * ((pairTerms m cp cq).map (fun t => if index4 t.2.2 = j then intWeight t.1 * mon xField t.2.1 else 0)).sum

def pptCellWeight (m : ℕ) (g1 g2 : Fin 210) (j : N4) : ℤ :=
  let a1 := g1.val / 21
  let iv1 := g1.val % 21
  let a2 := g2.val / 21
  let iw2 := g2.val % 21
  let bw := code1Word iv1 ++ code1Word iw2
  (if index4 bw = j then kxVal m a1 a2 else 0) +
  (if a1 ≤ a2 then ∑ c : Fin 20, if index4 (c.val :: bw) = j then tapWt (a2 - a1) c.val else 0 else 0)

theorem ppt_grouped_210_eq (m : ℕ) {cols : ℕ} (g : Fin cols → Fin cols → ℤ)
    (aOf : Fin cols → Fin 10) (wcOf vcOf : Fin cols → Fin 21)
    (H : Fin 210 → Fin 210 → ℤ)
    (hH : ∀ g1 g2 : Fin 210, H g1 g2 =
      ∑ p : Fin cols, ∑ q : Fin cols,
        if (21 * (aOf p).val + (vcOf p).val = g1.val) ∧
           (21 * (aOf q).val + (wcOf q).val = g2.val) then
          g p q * (mon xField (code1Word (wcOf p).val) * mon xField (code1Word (vcOf q).val))
        else 0)
    (j : N4) :
    (∑ p : Fin cols, ∑ q : Fin cols,
      pptPairTerm m (g p q)
        ((aOf p).val, (code1Word (wcOf p).val, code1Word (vcOf p).val))
        ((aOf q).val, (code1Word (wcOf q).val, code1Word (vcOf q).val)) j) =
    ∑ g2 : Fin 210, ∑ g1 : Fin 210, H g1 g2 * pptCellWeight m g1 g2 j := by
  simp_rw [hH, Finset.sum_mul]
  trans (∑ p : Fin cols, ∑ q : Fin cols, ∑ g2 : Fin 210, ∑ g1 : Fin 210,
      (if (21 * (aOf p).val + (vcOf p).val = g1.val) ∧
          (21 * (aOf q).val + (wcOf q).val = g2.val) then
        g p q * (mon xField (code1Word (wcOf p).val) * mon xField (code1Word (vcOf q).val)) else 0) *
      pptCellWeight m g1 g2 j)
  · apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
    unfold pptPairTerm
    rw [ppt_kernel_split m _ _ (aOf q).isLt j]
    let gp : Fin 210 := ⟨21 * (aOf p).val + (vcOf p).val, by have := (aOf p).isLt; have := (vcOf p).isLt; omega⟩
    let gq : Fin 210 := ⟨21 * (aOf q).val + (wcOf q).val, by have := (aOf q).isLt; have := (wcOf q).isLt; omega⟩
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
    have hgp : gp.val / 21 = (aOf p).val ∧ gp.val % 21 = (vcOf p).val := by
      dsimp [gp]; have := (vcOf p).isLt; omega
    have hgq : gq.val / 21 = (aOf q).val ∧ gq.val % 21 = (wcOf q).val := by
      dsimp [gq]; have := (wcOf q).isLt; omega
    dsimp only [gp, gq, pptCellWeight] at hgp hgq ⊢
    rw [hgp.1, hgp.2, hgq.1, hgq.2]
    simp only [and_self, ite_true]
    ring
  · trans (∑ p : Fin cols, ∑ g2 : Fin 210, ∑ q : Fin cols, ∑ g1 : Fin 210,
        (if (21 * (aOf p).val + (vcOf p).val = g1.val) ∧
            (21 * (aOf q).val + (wcOf q).val = g2.val) then
          g p q * (mon xField (code1Word (wcOf p).val) * mon xField (code1Word (vcOf q).val)) else 0) *
        pptCellWeight m g1 g2 j)
    · apply Finset.sum_congr rfl; intro p _; exact Finset.sum_comm
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro g2 _
    trans (∑ p : Fin cols, ∑ g1 : Fin 210, ∑ q : Fin cols,
        (if (21 * (aOf p).val + (vcOf p).val = g1.val) ∧
            (21 * (aOf q).val + (wcOf q).val = g2.val) then
          g p q * (mon xField (code1Word (wcOf p).val) * mon xField (code1Word (vcOf q).val)) else 0) *
        pptCellWeight m g1 g2 j)
    · apply Finset.sum_congr rfl; intro p _; exact Finset.sum_comm
    exact Finset.sum_comm

theorem sum_g1_split (m : ℕ) (H : Fin 210 → Fin 210 → ℤ) (g2 : Fin 210) (j : N4) :
    (∑ g1 : Fin 210, H g1 g2 * pptCellWeight m g1 g2 j) =
    ∑ iv1 : Fin 21,
      let a2 := g2.val / 21
      let iw2 := g2.val % 21
      let bw := code1Word iv1.val ++ code1Word iw2
      (if index4 bw = j then
        ∑ a1 : Fin 10, kxVal m a1.val a2 * H ⟨21 * a1.val + iv1.val, by omega⟩ g2 else 0) +
      (∑ c : Fin 20, if index4 (c.val :: bw) = j then
        ∑ a1 : Fin 10, (if a1.val ≤ a2 then tapWt (a2 - a1.val) c.val * H ⟨21 * a1.val + iv1.val, by omega⟩ g2 else 0)
       else 0) := by
  let e1 : (Fin 21 × Fin 10) ≃ Fin 210 :=
    { toFun := fun x => ⟨21 * x.2.val + x.1.val, by omega⟩
      invFun := fun k => (⟨k.val % 21, by omega⟩, ⟨k.val / 21, by omega⟩)
      left_inv := fun ⟨iv, a⟩ => by apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
      right_inv := fun k => by apply Fin.ext; dsimp; omega }
  rw [← Equiv.sum_comp e1, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro iv1 _
  have hterm (a1 : Fin 10) :
      H (e1 (iv1, a1)) g2 * pptCellWeight m (e1 (iv1, a1)) g2 j =
      (if index4 (code1Word iv1.val ++ code1Word (g2.val % 21)) = j then
        kxVal m a1.val (g2.val / 21) * H ⟨21 * a1.val + iv1.val, by omega⟩ g2 else 0) +
      (∑ c : Fin 20, if index4 (c.val :: (code1Word iv1.val ++ code1Word (g2.val % 21))) = j then
        if a1.val ≤ g2.val / 21 then
          tapWt (g2.val / 21 - a1.val) c.val * H ⟨21 * a1.val + iv1.val, by omega⟩ g2 else 0
       else 0) := by
    have hd : (21 * a1.val + iv1.val) / 21 = a1.val := by have := iv1.isLt; omega
    have hm : (21 * a1.val + iv1.val) % 21 = iv1.val := by have := iv1.isLt; omega
    have he1 : e1 (iv1, a1) = ⟨21 * a1.val + iv1.val, by omega⟩ := rfl
    have he1v : (e1 (iv1, a1)).val = 21 * a1.val + iv1.val := rfl
    dsimp only [pptCellWeight]
    rw [he1v, hd, hm, he1, mul_add]
    congr 1
    · split_ifs <;> ring
    · split_ifs with hle
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; split_ifs <;> ring
      · rw [mul_zero]; symm; apply Finset.sum_eq_zero; intro c _; simp
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · split_ifs
    · rfl
    · simp
  · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c _
    split_ifs
    · rfl
    · simp

/-! ### 5. Grouped vector builders and single-pass `scatterPPT` -/

def buildLeftVec (cols rank : ℕ) (infoT : BTree PptInfo) (uColT : BTree (List ℤ)) (g1 : ℕ) : List ℤ :=
  (List.range cols).foldl (fun acc p =>
    let inf := BTree.get infoT p
    if decide (21 * inf.1 + inf.2.2.1 = g1) then
      match forceListInt (vecAddScaled inf.2.2.2.1 acc (BTree.get uColT p)) with
      | .val next => next
      | .dummy => acc
    else acc) (List.replicate rank 0)

def buildRightVec (cols rank : ℕ) (infoT : BTree PptInfo) (uColT : BTree (List ℤ)) (g2 : ℕ) : List ℤ :=
  (List.range cols).foldl (fun acc q =>
    let inf := BTree.get infoT q
    if decide (21 * inf.1 + inf.2.1 = g2) then
      match forceListInt (vecAddScaled inf.2.2.2.2 acc (BTree.get uColT q)) with
      | .val next => next
      | .dummy => acc
    else acc) (List.replicate rank 0)

theorem buildLeftVec_spec (cols rank : ℕ) (infoT : BTree PptInfo) (uColT : BTree (List ℤ))
    (huLen : ∀ p < cols, (BTree.get uColT p).length = rank) (g1 : ℕ) :
    (buildLeftVec cols rank infoT uColT g1).length = rank ∧
    ∀ r < rank, ((buildLeftVec cols rank infoT uColT g1)[r]?).getD 0 =
      ∑ p ∈ Finset.range cols,
        let inf := BTree.get infoT p
        if 21 * inf.1 + inf.2.2.1 = g1 then ((BTree.get uColT p)[r]?).getD 0 * inf.2.2.2.1 else 0 := by
  unfold buildLeftVec
  simp only [forceListInt_eq]
  have hgen : ∀ n ≤ cols,
      let v := (List.range n).foldl (fun acc p =>
        let inf := BTree.get infoT p
        if decide (21 * inf.1 + inf.2.2.1 = g1) then
          vecAddScaled inf.2.2.2.1 acc (BTree.get uColT p)
        else acc) (List.replicate rank 0)
      v.length = rank ∧ ∀ r < rank, (v[r]?).getD 0 =
        ∑ p ∈ Finset.range n,
          let inf := BTree.get infoT p
          if 21 * inf.1 + inf.2.2.1 = g1 then ((BTree.get uColT p)[r]?).getD 0 * inf.2.2.2.1 else 0 := by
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
        if decide (21 * inf.1 + inf.2.2.1 = g1) then
          vecAddScaled inf.2.2.2.1 acc (BTree.get uColT p)
        else acc) (List.replicate rank 0)
      have hum : (BTree.get uColT m).length = rank := huLen m (by omega)
      split_ifs with hc
      · have hc' := of_decide_eq_true hc
        refine ⟨by rw [vecAddScaled_length, hmLen], fun r hr => ?_⟩
        rw [vecAddScaled_getD _ prev _ (hmLen.trans hum.symm) r (hmLen ▸ hr), hmGet r hr, Finset.sum_range_succ]
        simp [hc']
      · have hc' : ¬(21 * (BTree.get infoT m).1 + (BTree.get infoT m).2.2.1 = g1) := by simpa using hc
        refine ⟨hmLen, fun r hr => ?_⟩
        rw [hmGet r hr, Finset.sum_range_succ]
        simp [hc']
  exact hgen cols le_rfl

theorem buildRightVec_spec (cols rank : ℕ) (infoT : BTree PptInfo) (uColT : BTree (List ℤ))
    (huLen : ∀ q < cols, (BTree.get uColT q).length = rank) (g2 : ℕ) :
    (buildRightVec cols rank infoT uColT g2).length = rank ∧
    ∀ r < rank, ((buildRightVec cols rank infoT uColT g2)[r]?).getD 0 =
      ∑ q ∈ Finset.range cols,
        let inf := BTree.get infoT q
        if 21 * inf.1 + inf.2.1 = g2 then ((BTree.get uColT q)[r]?).getD 0 * inf.2.2.2.2 else 0 := by
  unfold buildRightVec
  simp only [forceListInt_eq]
  have hgen : ∀ n ≤ cols,
      let v := (List.range n).foldl (fun acc q =>
        let inf := BTree.get infoT q
        if decide (21 * inf.1 + inf.2.1 = g2) then
          vecAddScaled inf.2.2.2.2 acc (BTree.get uColT q)
        else acc) (List.replicate rank 0)
      v.length = rank ∧ ∀ r < rank, (v[r]?).getD 0 =
        ∑ q ∈ Finset.range n,
          let inf := BTree.get infoT q
          if 21 * inf.1 + inf.2.1 = g2 then ((BTree.get uColT q)[r]?).getD 0 * inf.2.2.2.2 else 0 := by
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
        if decide (21 * inf.1 + inf.2.1 = g2) then
          vecAddScaled inf.2.2.2.2 acc (BTree.get uColT q)
        else acc) (List.replicate rank 0)
      have hum : (BTree.get uColT m).length = rank := huLen m (by omega)
      split_ifs with hc
      · have hc' := of_decide_eq_true hc
        refine ⟨by rw [vecAddScaled_length, hmLen], fun r hr => ?_⟩
        rw [vecAddScaled_getD _ prev _ (hmLen.trans hum.symm) r (hmLen ▸ hr), hmGet r hr, Finset.sum_range_succ]
        simp [hc']
      · have hc' : ¬(21 * (BTree.get infoT m).1 + (BTree.get infoT m).2.1 = g2) := by simpa using hc
        refine ⟨hmLen, fun r hr => ?_⟩
        rw [hmGet r hr, Finset.sum_range_succ]
        simp [hc']
  exact hgen cols le_rfl

def scatterZeroOrWord (cacheT : BTree RawWord) (lutT : BTree ℕ) (w : RawWord) (δ : ℤ) (t : BTree ℤ) : Option (BTree ℤ) :=
  if δ == 0 then some t else scatterWord cacheT lutT w δ t

theorem scatterZeroOrWord_spec {lutT : BTree ℕ} {w : RawWord} {δ : ℤ} {t t' : BTree ℤ}
    (hwf : BTree.WF 11 t)
    (hs : scatterZeroOrWord (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT w δ t = some t') :
    BTree.WF 11 t' ∧ ∀ j : N4, BTree.get t' j.val = BTree.get t j.val + (if index4 w = j then δ else 0) := by
  unfold scatterZeroOrWord at hs
  by_cases h0 : (δ == 0) = true
  · rw [if_pos h0] at hs
    obtain rfl := Option.some.inj hs
    have hd0 : δ = 0 := beq_iff_eq.mp h0
    subst hd0
    exact ⟨hwf, fun _ => by simp⟩
  · rw [if_neg h0] at hs
    exact scatterWord_spec hwf hs

theorem dotList_all_zero_right : ∀ (xs ys : List ℤ), (ys.all (· == 0)) = true → dotList xs ys = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hy0 : y = 0 := beq_iff_eq.mp h.1
    subst hy0
    simp [dotList, mulZero, dotList_all_zero_right xs ys h.2]

def scatterPPTPair (cacheT : BTree RawWord) (lutT : BTree ℕ) (kxT tapT : BTree (BTree ℤ))
    (leftT : BTree (List ℤ)) (rVec : List ℤ) (a2 iw2 iv1 : ℕ) (t : BTree ℤ) : Option (BTree ℤ) :=
  match strictOfList forceInt 0 4 ((List.range 10).map (fun a1 => dotList (BTree.get leftT (21 * a1 + iv1)) rVec)) with
  | .dummy => none
  | .val hqT =>
    let bw := code1Word iv1 ++ code1Word iw2
    let v0 : ℤ := ((List.range 10).map (fun a1 => BTree.get (BTree.get kxT a1) a2 * BTree.get hqT a1)).sum
    let o1 := scatterZeroOrWord cacheT lutT bw v0 t
    (List.range (min 20 (2 * (a2 + 1)))).foldl (fun acc2 c => acc2.bind fun t2 =>
      let vy : ℤ := ((List.range (a2 + 1)).map (fun a1 =>
        BTree.get (BTree.get tapT (a2 - a1)) c * BTree.get hqT a1)).sum
      scatterZeroOrWord cacheT lutT (c :: bw) vy t2) o1

def scatterPPT (cacheT : BTree RawWord) (lutT : BTree ℕ) (kxT tapT : BTree (BTree ℤ))
    (leftT rightT : BTree (List ℤ)) : Option (BTree ℤ) :=
  (List.range 210).foldl (fun acc g2 => acc.bind fun t =>
    let rVec := BTree.get rightT g2
    if rVec.all (· == 0) then some t else
    let a2 := g2 / 21
    let iw2 := g2 % 21
    (List.range 21).foldl (fun acc1 iv1 => acc1.bind fun t1 =>
      scatterPPTPair cacheT lutT kxT tapT leftT rVec a2 iw2 iv1 t1) (some t)) (some (BTree.zero 11))

theorem scatterPPTPair_spec (m : ℕ) {lutT : BTree ℕ} {kxT tapT : BTree (BTree ℤ)}
    {leftT : BTree (List ℤ)} {rVec : List ℤ} {a2 iw2 iv1 : ℕ} {t t' : BTree ℤ}
    (ha2 : a2 < 10)
    (hkx : ∀ a b : Fin 10, BTree.get (BTree.get kxT a.val) b.val = kxVal m a.val b.val)
    (htap : ∀ d : Fin 10, ∀ c : Fin 20, BTree.get (BTree.get tapT d.val) c.val = tapWt d.val c.val)
    (hwf : BTree.WF 11 t)
    (hs : scatterPPTPair (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT kxT tapT leftT rVec a2 iw2 iv1 t = some t') :
    BTree.WF 11 t' ∧
    ∀ j : N4, BTree.get t' j.val = BTree.get t j.val +
      ((if index4 (code1Word iv1 ++ code1Word iw2) = j then
          ∑ a1 : Fin 10, kxVal m a1.val a2 * dotList (BTree.get leftT (21 * a1.val + iv1)) rVec else 0) +
       (∑ c : Fin 20, if index4 (c.val :: (code1Word iv1 ++ code1Word iw2)) = j then
          ∑ a1 : Fin 10, (if a1.val ≤ a2 then tapWt (a2 - a1.val) c.val * dotList (BTree.get leftT (21 * a1.val + iv1)) rVec else 0)
        else 0)) := by
  unfold scatterPPTPair at hs
  simp only [strictOfList_eq forceInt forceInt_eq] at hs
  set cacheT := BTree.ofList [] 11 Frontier580WordCache.cache.toList
  set bw := code1Word iv1 ++ code1Word iw2
  set hqT : BTree ℤ := BTree.ofList 0 4 ((List.range 10).map (fun a1 => dotList (BTree.get leftT (21 * a1 + iv1)) rVec))
  have hhqGet (a1 : ℕ) (ha1 : a1 < 10) : BTree.get hqT a1 = dotList (BTree.get leftT (21 * a1 + iv1)) rVec := by
    rw [BTree.get_ofList 0 4 _ a1 (by omega)]
    simp [List.getElem?_map, List.getElem?_range ha1]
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
          ∑ a1 : Fin 10, (if a1.val ≤ a2 then tapWt (a2 - a1.val) c * dotList (BTree.get leftT (21 * a1.val + iv1)) rVec else 0)
        else 0)]
    have hsub : Finset.range (min 20 (2 * (a2 + 1))) ⊆ Finset.range 20 :=
      Finset.range_mono (Nat.min_le_left _ _)
    trans (∑ c ∈ Finset.range (min 20 (2 * (a2 + 1))),
        if index4 (c :: bw) = j then
          ∑ a1 : Fin 10, (if a1.val ≤ a2 then tapWt (a2 - a1.val) c * dotList (BTree.get leftT (21 * a1.val + iv1)) rVec else 0)
        else 0)
    · apply Finset.sum_congr rfl; intro c hc
      have hc20 : c < 20 := Finset.mem_range.mp (hsub hc)
      split_ifs
      · simp only [vy, list_range_sum]
        rw [Fin.sum_univ_eq_sum_range (fun a1 => BTree.get (BTree.get tapT (a2 - a1)) c * BTree.get hqT a1),
            Fin.sum_univ_eq_sum_range (fun a1 => if a1 ≤ a2 then tapWt (a2 - a1) c * dotList (BTree.get leftT (21 * a1 + iv1)) rVec else 0),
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

theorem scatterPPT_spec (m : ℕ) {lutT : BTree ℕ} {kxT tapT : BTree (BTree ℤ)}
    {leftT rightT : BTree (List ℤ)} {tFinal : BTree ℤ}
    (hkx : ∀ a b : Fin 10, BTree.get (BTree.get kxT a.val) b.val = kxVal m a.val b.val)
    (htap : ∀ d : Fin 10, ∀ c : Fin 20, BTree.get (BTree.get tapT d.val) c.val = tapWt d.val c.val)
    (hs : scatterPPT (BTree.ofList [] 11 Frontier580WordCache.cache.toList) lutT kxT tapT leftT rightT = some tFinal) :
    BTree.WF 11 tFinal ∧
    ∀ j : N4, BTree.get tFinal j.val =
      ∑ g2 : Fin 210, ∑ iv1 : Fin 21,
        let a2 := g2.val / 21
        let iw2 := g2.val % 21
        let bw := code1Word iv1.val ++ code1Word iw2
        let rVec := BTree.get rightT g2.val
        (if index4 bw = j then
          ∑ a1 : Fin 10, kxVal m a1.val a2 * dotList (BTree.get leftT (21 * a1.val + iv1.val)) rVec else 0) +
        (∑ c : Fin 20, if index4 (c.val :: bw) = j then
          ∑ a1 : Fin 10, (if a1.val ≤ a2 then tapWt (a2 - a1.val) c.val * dotList (BTree.get leftT (21 * a1.val + iv1.val)) rVec else 0)
         else 0) := by
  unfold scatterPPT at hs
  set cacheT := BTree.ofList [] 11 Frontier580WordCache.cache.toList
  obtain ⟨t0, ho0, hfold⟩ := foldl_range_tree 210
    (fun g2 t =>
      let rVec := BTree.get rightT g2
      if rVec.all (· == 0) then some t else
      (List.range 21).foldl (fun acc1 iv1 => acc1.bind fun t1 =>
        scatterPPTPair cacheT lutT kxT tapT leftT rVec (g2 / 21) (g2 % 21) iv1 t1) (some t))
    (fun g2 j =>
      ∑ iv1 : Fin 21,
        let a2 := g2 / 21
        let iw2 := g2 % 21
        let bw := code1Word iv1.val ++ code1Word iw2
        let rVec := BTree.get rightT g2
        (if index4 bw = j then
          ∑ a1 : Fin 10, kxVal m a1.val a2 * dotList (BTree.get leftT (21 * a1.val + iv1.val)) rVec else 0) +
        (∑ c : Fin 20, if index4 (c.val :: bw) = j then
          ∑ a1 : Fin 10, (if a1.val ≤ a2 then tapWt (a2 - a1.val) c.val * dotList (BTree.get leftT (21 * a1.val + iv1.val)) rVec else 0)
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
        have hd0 (a1 : Fin 10) : dotList (BTree.get leftT (21 * a1.val + iv1.val)) rVec = 0 :=
          dotList_all_zero_right _ _ hz
        simp [hd0]
      · rw [if_neg hz] at hst
        obtain ⟨ti, hoi, h21⟩ := foldl_range_tree 21
          (fun iv1 t1 => scatterPPTPair cacheT lutT kxT tapT leftT rVec (g2 / 21) (g2 % 21) iv1 t1)
          (fun iv1 j =>
            let a2 := g2 / 21
            let iw2 := g2 % 21
            let bw := code1Word iv1 ++ code1Word iw2
            (if index4 bw = j then
              ∑ a1 : Fin 10, kxVal m a1.val a2 * dotList (BTree.get leftT (21 * a1.val + iv1)) rVec else 0) +
            (∑ c : Fin 20, if index4 (c.val :: bw) = j then
              ∑ a1 : Fin 10, (if a1.val ≤ a2 then tapWt (a2 - a1.val) c.val * dotList (BTree.get leftT (21 * a1.val + iv1)) rVec else 0)
             else 0))
          (fun iv1 _ t1 t1' hwf1 hs1 => scatterPPTPair_spec m (by omega) hkx htap hwf1 hs1)
          (some t) t' hst
        obtain rfl := Option.some.inj hoi
        obtain ⟨hwf', hget'⟩ := h21 hwf
        exact ⟨hwf', fun j => by rw [hget' j, Finset.sum_range]⟩)
    (some (BTree.zero 11)) tFinal hs
  obtain rfl := Option.some.inj ho0
  obtain ⟨hwfFin, hgetFin⟩ := hfold (BTree.wf_zero 11)
  refine ⟨hwfFin, fun j => ?_⟩
  rw [hgetFin j, BTree.get_zero, zero_add, Finset.sum_range]

/-! ### 6. Main direct PPT checker and soundness theorem -/

def checkPptDirect (m B : ℕ) (u : Frontier580.Rows) (colArr : Array ℤ) : Bool :=
  match strictOfList forceListNat [] 11 Frontier580WordCache.cache.toList,
        strictBuildLutTree,
        strictOfList forceInt 0 5 xLet.toList with
  | .val cacheT, .val lutT, .val xLetT =>
    match buildPptInfos xLetT (pptCols B) with
    | none => false
    | some infos =>
      let cols := infos.length
      let uRows := u.toList.map Array.toList
      if !(decide (cols < 2048) && uRows.all (fun r => decide (r.length = cols))) then false
      else
        let rank := uRows.length
        match strictOfList forcePptInfo pptInfoDflt 11 infos,
              strictOfList forceListInt [] 11 (transposeL cols uRows),
              strictOfList forceBTreeInt (BTree.zero 4) 4 ((kxTab m).toList.map (fun r => BTree.ofList 0 4 r.toList)),
              strictOfList forceBTreeInt (BTree.zero 5) 4 (tapTab.toList.map (fun r => BTree.ofList 0 5 r.toList)) with
        | .val infoT, .val uColT, .val kxT, .val tapT =>
          match strictOfList forceListInt [] 8 ((List.range 210).map (buildLeftVec cols rank infoT uColT)),
                strictOfList forceListInt [] 8 ((List.range 210).map (buildRightVec cols rank infoT uColT)) with
          | .val leftT, .val rightT =>
            match scatterPPT cacheT lutT kxT tapT leftT rightT with
            | none => false
            | some accFinal =>
              decide (colArr.toList = (List.range 580).map (fun j => BTree.get accFinal j))
          | _, _ => false
        | _, _, _, _ => false
  | _, _, _ => false

theorem ppt_direct_sound (m : ℕ) (hm : m = 1 ∨ m = 2) (B : ℕ) (u : Frontier580.Rows)
    (colArr : Array ℤ) (hOk : checkPptDirect m B u colArr = true)
    (v : IntBank4) (j : N4) :
    packBank4 xField (iscatter5 m v (.ppt B u)) j = packBank4 xField v j + item colArr j.val := by
  unfold checkPptDirect at hOk
  rw [strictOfList_eq forceListNat forceListNat_eq,
      strictBuildLutTree_eq,
      strictOfList_eq forceInt forceInt_eq] at hOk
  try dsimp only at hOk
  set cacheT := BTree.ofList [] 11 Frontier580WordCache.cache.toList
  generalize buildLutTree = lutT at hOk
  set xLetT := BTree.ofList 0 5 xLet.toList
  cases hInfoOpt : buildPptInfos xLetT (pptCols B) with
  | none => rw [hInfoOpt] at hOk; cases hOk
  | some infos =>
    rw [hInfoOpt] at hOk
    try dsimp only at hOk
    obtain ⟨hILen, hIGet⟩ := buildPptInfos_spec (pptCols B) infos hInfoOpt
    set cols := infos.length
    set uRows := u.toList.map Array.toList
    by_cases hRect : (decide (cols < 2048) && uRows.all (fun r => decide (r.length = cols))) = true
    · rw [hRect] at hOk
      try dsimp only at hOk
      rw [if_neg (by decide)] at hOk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hRect
      obtain ⟨hCols2048, hRowLen⟩ := hRect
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
      set leftT := BTree.ofList [] 8 ((List.range 210).map (buildLeftVec cols rank infoT uColT))
      set rightT := BTree.ofList [] 8 ((List.range 210).map (buildRightVec cols rank infoT uColT))
      have hkx_eq := kxT_eq m hm
      have htap_eq := tapT_eq
      generalize BTree.ofList (BTree.zero 4) 4 ((kxTab m).toList.map (fun r => BTree.ofList 0 4 r.toList)) = kxT at hOk hkx_eq
      generalize BTree.ofList (BTree.zero 5) 4 (tapTab.toList.map (fun r => BTree.ofList 0 5 r.toList)) = tapT at hOk htap_eq
      cases hSc : scatterPPT cacheT lutT kxT tapT leftT rightT with
      | none => rw [hSc] at hOk; cases hOk
      | some accFinal =>
        simp only [hSc, decide_eq_true_eq] at hOk
        have hColItem : item colArr j.val = BTree.get accFinal j.val := by
          have hget := congrArg (fun l : List ℤ => (l[j.val]?).getD 0) hOk
          simp only [List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
            Array.getElem?_toList] at hget
          simpa [item] using hget
        rw [hColItem]
        obtain ⟨_, hGetSc⟩ := scatterPPT_spec m hkx_eq htap_eq hSc
        rw [hGetSc j]
        have hInfoSpec (p : Fin cols) :
            let c := (pptCols B)[p.val]'(by omega)
            let inf := BTree.get infoT p.val
            c.1 < 10 ∧ inf.1 = c.1 ∧
            inf.2.1 < 21 ∧ code1Word inf.2.1 = c.2.1 ∧
            inf.2.2.1 < 21 ∧ code1Word inf.2.2.1 = c.2.2 ∧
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
        let wcOf (p : Fin cols) : Fin 21 := ⟨(BTree.get infoT p.val).2.1, (hInfoSpec p).2.2.1⟩
        let vcOf (p : Fin cols) : Fin 21 := ⟨(BTree.get infoT p.val).2.2.1, (hInfoSpec p).2.2.2.2.1⟩
        have hLeftSpec (g1 : Fin 210) :
            (BTree.get leftT g1.val).length = rank ∧
            ∀ r : Fin rank, ((BTree.get leftT g1.val)[r.val]?).getD 0 =
              ∑ p : Fin cols,
                if 21 * (aOf p).val + (vcOf p).val = g1.val then
                  coord u r.val p.val * mon xField (code1Word (wcOf p).val) else 0 := by
          rw [BTree.get_ofList [] 8 _ g1.val (by omega), List.getElem?_map, List.getElem?_range g1.isLt,
            Option.map_some, Option.getD_some]
          obtain ⟨hl, hg⟩ := buildLeftVec_spec cols rank infoT uColT huColLen g1.val
          refine ⟨hl, fun r => ?_⟩
          rw [hg r.val r.isLt, Finset.sum_range]
          apply Finset.sum_congr rfl; intro p _
          have hs := hInfoSpec p
          dsimp only [aOf, wcOf, vcOf] at hs ⊢
          split_ifs
          · rw [huColGet p r, hs.2.2.2.2.2.2.1, ← hs.2.2.2.1]
          · rfl
        have hRightSpec (g2 : Fin 210) :
            (BTree.get rightT g2.val).length = rank ∧
            ∀ r : Fin rank, ((BTree.get rightT g2.val)[r.val]?).getD 0 =
              ∑ q : Fin cols,
                if 21 * (aOf q).val + (wcOf q).val = g2.val then
                  coord u r.val q.val * mon xField (code1Word (vcOf q).val) else 0 := by
          rw [BTree.get_ofList [] 8 _ g2.val (by omega), List.getElem?_map, List.getElem?_range g2.isLt,
            Option.map_some, Option.getD_some]
          obtain ⟨hl, hg⟩ := buildRightVec_spec cols rank infoT uColT huColLen g2.val
          refine ⟨hl, fun r => ?_⟩
          rw [hg r.val r.isLt, Finset.sum_range]
          apply Finset.sum_congr rfl; intro q _
          have hs := hInfoSpec q
          dsimp only [aOf, wcOf, vcOf] at hs ⊢
          split_ifs
          · rw [huColGet q r, hs.2.2.2.2.2.2.2, ← hs.2.2.2.2.2.1]
          · rfl
        let H (g1 g2 : Fin 210) : ℤ := dotList (BTree.get leftT g1.val) (BTree.get rightT g2.val)
        have hHExp (g1 g2 : Fin 210) :
            H g1 g2 =
              ∑ p : Fin cols, ∑ q : Fin cols,
                if (21 * (aOf p).val + (vcOf p).val = g1.val) ∧
                   (21 * (aOf q).val + (wcOf q).val = g2.val) then
                  intGram u p.val q.val * (mon xField (code1Word (wcOf p).val) * mon xField (code1Word (vcOf q).val))
                else 0 := by
          dsimp only [H]
          rw [dotList_eq_sum _ _ rank (hLeftSpec g1).1 (hRightSpec g2).1]
          simp_rw [(hLeftSpec g1).2, (hRightSpec g2).2, Finset.sum_mul]
          trans (∑ r : Fin rank, ∑ p : Fin cols, ∑ q : Fin cols,
              (if 21 * (aOf p).val + (vcOf p).val = g1.val then
                coord u r.val p.val * mon xField (code1Word (wcOf p).val) else 0) *
              (if 21 * (aOf q).val + (wcOf q).val = g2.val then
                coord u r.val q.val * mon xField (code1Word (vcOf q).val) else 0))
          · apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro p _
            rw [Finset.mul_sum]
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q _
          by_cases hp1 : 21 * (aOf p).val + (vcOf p).val = g1.val <;>
            by_cases hq2 : 21 * (aOf q).val + (wcOf q).val = g2.val
          · simp only [hp1, hq2, and_self, ite_true]
            have hgr : intGram u p.val q.val = ∑ r : Fin rank, coord u r.val p.val * coord u r.val q.val := by
              rw [gram_int, ← Fin.sum_congr' _ hRankEq.symm]; rfl
            rw [hgr, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro r _; ring
          · simp [hp1, hq2]
          · simp [hp1, hq2]
          · simp [hp1, hq2]
        simp only [iscatter5]
        rw [packBank4_iexpand (pptColumns B) u (pairTerms m)
          (fun _ ha _ hb _ ht => ppt_permitted ha hb m ht) v xField j]
        apply congrArg (packBank4 xField v j + ·)
        have hcsLen : (pptColumns B).length = cols := by rw [pptColumns_eq, hILen]
        let eLen : Fin cols ≃ Fin (pptColumns B).length := finCongr hcsLen.symm
        rw [← Equiv.sum_comp eLen]
        simp_rw [← Equiv.sum_comp eLen]
        have hColEq (p : Fin cols) :
            (pptColumns B).get (eLen p) = ((aOf p).val, (code1Word (wcOf p).val, code1Word (vcOf p).val)) := by
          have hs := hInfoSpec p
          have hq : (pptColumns B)[p.val]? = (pptCols B)[p.val]? := by rw [pptColumns_eq]
          have hp1 : p.val < (pptColumns B).length := by omega
          have hp2 : p.val < (pptCols B).length := by omega
          rw [List.getElem?_eq_getElem hp1, List.getElem?_eq_getElem hp2] at hq
          have he := Option.some.inj hq
          rcases hc : (pptCols B)[p.val]'hp2 with ⟨ca, ⟨cw, cv⟩⟩
          rw [hc] at hs he
          have hev : (eLen p).val = p.val := rfl
          simp only [List.get_eq_getElem, hev, he]
          dsimp only [aOf, wcOf, vcOf]
          rw [hs.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1]
        trans (∑ p : Fin cols, ∑ q : Fin cols,
            pptPairTerm m (intGram u p.val q.val)
              ((aOf p).val, (code1Word (wcOf p).val, code1Word (vcOf p).val))
              ((aOf q).val, (code1Word (wcOf q).val, code1Word (vcOf q).val)) j)
        · apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
          have hpv : (eLen p).val = p.val := rfl
          have hqv : (eLen q).val = q.val := rfl
          rw [hpv, hqv, hColEq p, hColEq q]; rfl
        · rw [ppt_grouped_210_eq m (fun p q => intGram u p.val q.val) aOf wcOf vcOf H hHExp j]
          apply Finset.sum_congr rfl; intro g2 _
          exact sum_g1_split m H g2 j
    · have hRectF : (decide (cols < 2048) && uRows.all (fun r => decide (r.length = cols))) = false :=
        Bool.eq_false_iff.mpr hRect
      rw [hRectF] at hOk
      simp only [Bool.not_false, ite_true] at hOk
      cases hOk

/-! ### 7. Meta-elaborator `frontier_ppt4_block name m B u` (zero intermediate witnesses) -/

def code1Meta : RawWord → ℕ
  | [] => 0
  | c :: _ => c + 1

elab "frontier_ppt4_block " id:ident mNum:num bNum:num uId:ident : command => do
  let m := mNum.getNat
  let B := bNum.getNat
  unless m = 1 ∨ m = 2 do throwError "the centering multiplicity must be 1 (Y blocks) or 2 (Z blocks)"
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
  let kx := kxTab m
  let tp := tapTab
  let xl := xLet
  let x1Meta (k : ℕ) : ℤ := if k = 0 then 1 else item xl (k - 1)
  let cs := pptCols B
  let metaArr : Array (ℕ × ℕ × ℕ) := (cs.map fun c => (c.1, code1Meta c.2.1, code1Meta c.2.2)).toArray
  let cols := metaArr.size
  let rank := uVal.size
  let leftTab : FortyBoxArray.Rows := Array.ofFn fun g1 : Fin 210 => Array.ofFn fun r : Fin rank =>
    let rowU := row uVal r.val
    (Array.range cols).foldl (fun acc p =>
      let mp := metaArr[p]!
      if 21 * mp.1 + mp.2.2 = g1.val then acc + item rowU p * x1Meta mp.2.1 else acc) 0
  let rightTab : FortyBoxArray.Rows := Array.ofFn fun g2 : Fin 210 => Array.ofFn fun r : Fin rank =>
    let rowU := row uVal r.val
    (Array.range cols).foldl (fun acc q =>
      let mq := metaArr[q]!
      if 21 * mq.1 + mq.2.1 = g2.val then acc + item rowU q * x1Meta mq.2.2 else acc) 0
  let mut colMut : Array Int := Array.replicate 580 0
  for g2 in [:210] do
    let rRow := row rightTab g2
    if !(rRow.toList.all (· == 0)) then
      let a2 := g2 / 21
      let iw2 := g2 % 21
      for iv1 in [:21] do
        let hq : Array Int := Array.ofFn fun a1 : Fin 10 => scalar (row leftTab (21 * a1.val + iv1)) rRow rank
        let bw := code1Word iv1 ++ code1Word iw2
        let v0 : ℤ := ((List.range 10).map (fun a1 => item (row kx a1) a2 * hq[a1]!)).sum
        if v0 != 0 then
          let d0 := fastIdxMeta lut bw
          colMut := colMut.set! d0 (colMut[d0]! + v0)
        for c in [:min 20 (2 * (a2 + 1))] do
          let vy : ℤ := ((List.range (a2 + 1)).map (fun a1 => item (row tp (a2 - a1)) c * hq[a1]!)).sum
          if vy != 0 then
            let dy := fastIdxMeta lut (c :: bw)
            colMut := colMut.set! dy (colMut[dy]! + vy)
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
    let t ← mkEq (mkApp4 (mkConst ``checkPptDirect) (mkNatLit m) (mkNatLit B) uExpr colE) (mkConst ``Bool.true)
    instantiateMVars t
  let okPf ← liftTermElabM <| mkEqRefl (mkConst ``Bool.true)
  liftCoreM <| addDecl <| .thmDecl {name := okName, levelParams := [], type := okTy, value := okPf}
  let hmPf ← liftTermElabM do
    let p ← mkDecideProof (mkOr (← mkEq (mkNatLit m) (mkNatLit 1)) (← mkEq (mkNatLit m) (mkNatLit 2)))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars p
  let pf := mkAppN (mkConst ``ppt_direct_sound) #[mkNatLit m, hmPf, mkNatLit B, uExpr, colE, mkConst okName]
  let ty ← liftTermElabM do
    let t ← inferType pf
    instantiateMVars t
  liftCoreM <| addDecl <| .thmDecl {name := ns, levelParams := [], type := ty, value := pf}

#print axioms Frontier580.symInt5_eq
#print axioms Frontier580Structural.icell4_sym_ints5
#print axioms Frontier580Structural.icell4_abs_ppt
#print axioms ppt_direct_sound
end FrontierPricePPT4
