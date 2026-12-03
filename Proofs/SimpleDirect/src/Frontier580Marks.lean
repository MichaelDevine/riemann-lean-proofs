/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Word marks on the 580 words, direct column-packing of the degree-four integer banks,
   symmetry, L1 bounds, radix uniqueness and the bucket-partition reduction.
   Degree-four companion of `FrontierPriceMarks`. Radix `B = 2^144`; the 20 letter marks separate
   all 580 words with largest word mark 2512. -/
import Frontier580Character
import Frontier318SparseRadix
import ReleaseArrayProducts
namespace Frontier580Structural
open Frontier580 Frontier580Character FrontierWords BigOperators
open Frontier318 (RawWord Pair Term Column sorted plusPair swap normal wordPair lfTerms cutTerms kernelTerms)

/-! ### 1. Word marks and radix field (B = 2^144, largest mark 2512) -/

def marks4 : Array ℕ :=
  Array.mk [165, 52, 5, 1, 400, 710, 919, 30, 1122, 17, 1593, 1332, 158, 89, 95, 102, 14, 24, 13, 9]

def mark4 (w : List ℕ) : ℕ := (w.map (fun c => marks4[c]?.getD 0)).sum

/-- Linear duplicate test with a bit set held in one natural number. -/
def distinctAux : List ℕ → ℕ → Bool
  | [], _ => true
  | v :: vs, acc => !(acc.testBit v) && distinctAux vs (acc ||| (1 <<< v))

theorem distinctAux_nodup : ∀ (l : List ℕ) (acc : ℕ), distinctAux l acc = true →
    l.Nodup ∧ ∀ v ∈ l, acc.testBit v = false
  | [], _, _ => ⟨List.nodup_nil, fun _ h => by simp at h⟩
  | v :: vs, acc, h => by
    simp only [distinctAux, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hn, hrest⟩ := distinctAux_nodup vs (acc ||| (1 <<< v)) h.2
    have hbit : (acc ||| (1 <<< v)).testBit v = true := by
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self, Bool.or_true]
    have hnot : v ∉ vs := fun hm => by
      have := hrest v hm
      rw [hbit] at this
      exact Bool.noConfusion this
    refine ⟨List.nodup_cons.mpr ⟨hnot, hn⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · have := hrest x hx
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
      exact this.1

def checkedMarks : Bool :=
  let ls := Frontier580WordCache.cache.toList.map mark4
  distinctAux ls 0 && ls.all (fun v => decide (v < 2513))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkedMarks_ok : checkedMarks = true := by decide +kernel

private theorem nodup_get_val_eq {α : Type} {l : List α} (hnd : l.Nodup)
    {n : ℕ} (hlen : l.length = n) {i j : Fin n}
    (h : l[i.val]'(by omega) = l[j.val]'(by omega)) : i = j := by
  have hget : l.get ⟨i.val, by omega⟩ = l.get ⟨j.val, by omega⟩ := by
    simpa [List.get_eq_getElem] using h
  exact Fin.ext (congrArg (Fin.val : Fin l.length → ℕ) (List.nodup_iff_injective_get.mp hnd hget))

theorem mark4_injective : Function.Injective (fun i : N4 => mark4 (indexedWord4 i)) := by
  have hc := checkedMarks_ok
  simp only [checkedMarks, Bool.and_eq_true] at hc
  have hnd : (words4.map mark4).Nodup := by
    simpa [Frontier580WordCache.linked] using (distinctAux_nodup _ _ hc.1).1
  have hlen : (words4.map mark4).length = 580 := by simp [length_words4]
  intro i j hin
  apply nodup_get_val_eq hnd hlen
  simpa [indexedWord4, List.get_eq_getElem] using hin

theorem mark4_lt (i : N4) : mark4 (indexedWord4 i) < 2513 := by
  have hc := checkedMarks_ok
  simp only [checkedMarks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  apply hc.2
  rw [Frontier580WordCache.linked]
  exact List.mem_map.mpr ⟨indexedWord4 i, indexedWord4_mem i, rfl⟩

def B : ℤ := 2 ^ 144
def xField (c : ℕ) : ℤ := B ^ (marks4[c]?.getD 0)

theorem mon_xField (w : List ℕ) : mon xField w = B ^ mark4 w := by
  induction w with
  | nil => simp [mon, mark4]
  | cons c cs ih =>
    unfold mon mark4 at ih ⊢
    simp only [List.map_cons, List.prod_cons, List.sum_cons, xField]
    rw [ih, ← pow_add]

theorem mon_append (x : ℕ → ℤ) (a b : RawWord) : mon x (a ++ b) = mon x a * mon x b := by
  simp [mon]

/-! ### 2. Permutation invariance of `sorted` and `index4` -/

theorem sorted_perm_eq {w₁ w₂ : RawWord} (h : w₁.Perm w₂) : sorted w₁ = sorted w₂ := by
  have p1 : (sorted w₁).Pairwise (· ≤ ·) := by
    simpa only [sorted, decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun (a b : ℕ) => decide (a ≤ b))
        (by intro a b c; simp only [decide_eq_true_eq]; omega)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) w₁)
  have p2 : (sorted w₂).Pairwise (· ≤ ·) := by
    simpa only [sorted, decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun (a b : ℕ) => decide (a ≤ b))
        (by intro a b c; simp only [decide_eq_true_eq]; omega)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) w₂)
  have hp : (sorted w₁).Perm (sorted w₂) :=
    ((List.mergeSort_perm w₁ _).trans h).trans (List.mergeSort_perm w₂ _).symm
  exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) p1 p2

theorem index4_perm {w₁ w₂ : RawWord} (h : w₁.Perm w₂) : index4 w₁ = index4 w₂ := by
  simp only [index4, sorted_perm_eq h]

def insSort (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insSort x ys

def fastSort : List ℕ → List ℕ
  | [] => []
  | x :: xs => insSort x (fastSort xs)

def fastCode (w : RawWord) : ℕ := w.foldl (fun acc c => 21 * acc + c + 1) 0

theorem insSort_perm (x : ℕ) (l : List ℕ) : (insSort x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insSort]
  | cons y ys ih =>
    unfold insSort
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem fastSort_perm (w : List ℕ) : (fastSort w).Perm w := by
  induction w with
  | nil => simp [fastSort]
  | cons x xs ih =>
    exact (insSort_perm x (fastSort xs)).trans (List.Perm.cons x ih)

def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && isSorted (b :: rest)

theorem pairwise_of_isSorted : ∀ w : List ℕ, isSorted w = true → w.Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail := pairwise_of_isSorted (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, htail⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact le_trans h.1 ((List.pairwise_cons.mp htail).1 x hx')

theorem sorted_eq_of_isSorted {w : RawWord} (h : isSorted w = true) : sorted w = w := by
  have p1 : (sorted w).Pairwise (· ≤ ·) := by
    simpa only [sorted, decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun (a b : ℕ) => decide (a ≤ b))
        (by intro a b c; simp only [decide_eq_true_eq]; omega)
        (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) w)
  exact (List.mergeSort_perm w _).eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    p1 (pairwise_of_isSorted w h)

theorem index4_eq_of_fastSort {w : RawWord} {k : N4}
    (h : fastSort w = Frontier580WordCache.cache[k.val]?.getD []) : index4 w = k := by
  have hmem := indexedWord4_mem k
  have hv := listed_valid4 hmem
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  have hperm : w.Perm (indexedWord4 k) :=
    (fastSort_perm w).symm.trans (by rw [h, Frontier580WordCache.entry k])
  have hlen : w.length ≤ 4 := by rw [hperm.length_eq]; exact length_le4 hmem
  have hcost : FrontierWords.cost w ≤ 10 := by
    have hce : FrontierWords.cost w = FrontierWords.cost (indexedWord4 k) :=
      (hperm.map FrontierWords.weight).sum_eq
    rw [hce]; exact hv.2
  exact (index4_eq_iff hlen hcost k).mpr (by rw [sorted_perm_eq hperm, sorted_listed4 hmem])

theorem index4_empty : index4 [] = (0 : N4) := by
  have h : indexedWord4 0 = [] := (Frontier580WordCache.entry 0).symm.trans (by decide +kernel)
  exact (index4_eq_iff (by simp) (by decide) 0).mpr (by rw [h]; simp [sorted])

/-! ### 3. `icell4` and `packBank4` fold expansions, symmetry, and L1 bounds -/

theorem gram_int (u : Rows) {n} (i j : Fin n) :
    intGram u i.val j.val = ∑ r : Fin u.size, coord u r.val i.val * coord u r.val j.val := by
  unfold intGram
  rw [← Array.sum_toList, Array.toList_map, ← List.sum_ofFn]
  apply congrArg List.sum; apply List.ext_getElem
  · simp
  · intro k _ h'
    simp [coord]

theorem intGram_sym (u : Rows) (i j : ℕ) : intGram u j i = intGram u i j := by
  unfold intGram
  congr 1
  apply Array.ext
  · simp
  · intro k hk _
    simp only [Array.getElem_map]
    exact mul_comm _ _

theorem icell4_izero (i j : N4) : icell4 izero4 i j = 0 := by
  simp [izero4, icell4, Vector.get_eq_getElem]

theorem icell4_iexpand {α : Type} (cs : List α) (u : Rows) (emit : α → α → List Term)
    (v : IntBank4) (i j : N4) :
    icell4 (iexpand4 cs u emit v) i j = icell4 v i j +
      ∑ p : Fin cs.length, ∑ q : Fin cs.length, intGram u p.val q.val *
        ((emit (cs.get p) (cs.get q)).map (fun t =>
          if index4 t.2.1 = i ∧ index4 t.2.2 = j then intWeight t.1 else 0)).sum := by
  let V : IntBank4 → ℤ := fun b => icell4 b i j
  have stepTerm (g : ℤ) (b : IntBank4) (t : Term) :
      V (iadd4 g b t) = V b + g * (if index4 t.2.1 = i ∧ index4 t.2.2 = j then intWeight t.1 else 0) := by
    simp only [V, iadd4, ibump4_cell]
    split_ifs <;> ring
  have inner (p q : Fin cs.length) (b : IntBank4) :
      V ((emit (cs.get p) (cs.get q)).foldl (iadd4 (intGram u p.val q.val)) b) =
      V b + intGram u p.val q.val * ((emit (cs.get p) (cs.get q)).map (fun t =>
        if index4 t.2.1 = i ∧ index4 t.2.2 = j then intWeight t.1 else 0)).sum := by
    rw [fold_charge b _ _ V _ (fun x t _ => stepTerm _ x t)]
    congr 1
    induction (emit (cs.get p) (cs.get q)) with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.sum_cons, mul_add] at *; rw [ih]
  unfold iexpand4
  change V _ = _
  rw [fold_charge v _ _ V (fun p => ∑ q : Fin cs.length, intGram u p.val q.val *
    ((emit (cs.get p) (cs.get q)).map (fun t =>
      if index4 t.2.1 = i ∧ index4 t.2.2 = j then intWeight t.1 else 0)).sum)]
  · rw [indexSum]
  · intro b p _
    rw [fold_charge _ _ _ V _ (fun a q _ => inner p q a), indexSum]

private theorem kernel_swap_sum (m a b : ℕ) (f : Term → ℤ) :
    ((kernelTerms m b a).map f).sum =
      ((kernelTerms m a b).map (fun t => f (t.1, swap t.2))).sum := by
  simp only [kernelTerms, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_map, Function.comp_def, swap, add_zero]
  have heq : (b = a) ↔ (a = b) := eq_comm
  simp only [heq]
  ring

private theorem lf_swap_term (t : Term) (p q : Column) (i j : N4) :
    (if index4 (plusPair t.2 (wordPair q p)).1 = j ∧ index4 (plusPair t.2 (wordPair q p)).2 = i then intWeight t.1 else 0) =
    (if index4 (plusPair (swap t.2) (wordPair p q)).1 = i ∧ index4 (plusPair (swap t.2) (wordPair p q)).2 = j then intWeight t.1 else 0) := by
  have h1 : (plusPair t.2 (wordPair q p)).1.Perm (plusPair (swap t.2) (wordPair p q)).2 := by
    simp only [plusPair, wordPair, swap]
    exact List.Perm.append_left _ List.perm_append_comm
  have h2 : (plusPair t.2 (wordPair q p)).2.Perm (plusPair (swap t.2) (wordPair p q)).1 := by
    simp only [plusPair, wordPair, swap]
    exact List.Perm.append_left _ List.perm_append_comm
  rw [index4_perm h1, index4_perm h2]
  simp only [and_comm]

theorem icell4_sym_iscatter (m : ℕ) (v : IntBank4) (b : Block4)
    (hv : ∀ i j, icell4 v j i = icell4 v i j) (i j : N4) :
    icell4 (iscatter4 m v b) j i = icell4 (iscatter4 m v b) i j := by
  cases b with
  | mk sh u =>
    cases sh with
    | cut4 s =>
      simp only [iscatter4, icell4_iexpand, hv i j]
      apply congrArg (icell4 v i j + ·)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      rw [intGram_sym]
      simp only [cutTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, and_comm]
    | lf4 B =>
      simp only [iscatter4, icell4_iexpand, hv i j]
      apply congrArg (icell4 v i j + ·)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      rw [intGram_sym]
      apply congrArg (intGram u p.val q.val * ·)
      simp only [lfTerms, List.map_map, Function.comp_def]
      rw [kernel_swap_sum m ((lfColumns4 B).get p).bin ((lfColumns4 B).get q).bin]
      apply congrArg List.sum
      apply List.map_congr_left; intro t _
      rcases t with ⟨wt, ⟨a, b⟩⟩
      exact lf_swap_term (wt, (b, a)) ((lfColumns4 B).get p) ((lfColumns4 B).get q) i j

theorem icell4_sym_ints (m : ℕ) (bs : List Block4) (i j : N4) :
    icell4 (ints4 m bs) j i = icell4 (ints4 m bs) i j := by
  have h : ∀ (l : List Block4) (v : IntBank4), (∀ a b, icell4 v b a = icell4 v a b) →
      ∀ a b, icell4 (l.foldl (iscatter4 m) v) b a = icell4 (l.foldl (iscatter4 m) v) a b := by
    intro l
    induction l with
    | nil => intro v hv a b; exact hv a b
    | cons b bs ih =>
      intro v hv a b'
      exact ih (iscatter4 m v b) (icell4_sym_iscatter m v b hv) a b'
  exact h bs izero4 (fun a b => by simp [icell4_izero]) i j

theorem symInt4_ints (m : ℕ) (bs : List Block4) (i j : N4) :
    symInt4 (ints4 m bs) i j = 2 * icell4 (ints4 m bs) i j := by
  unfold symInt4
  rw [icell4_sym_ints]
  ring

/-! ### 4. Direct column packing (`packBank4`) -/

def packBank4 (x : ℕ → ℤ) (v : IntBank4) (j : N4) : ℤ :=
  ∑ i : N4, icell4 v i j * mon x (indexedWord4 i)

theorem packBank4_izero (x : ℕ → ℤ) (j : N4) : packBank4 x izero4 j = 0 := by
  simp [packBank4, icell4_izero]

theorem packBank4_ibump (x : ℕ → ℤ) (v : IntBank4) (i₀ j₀ : N4) (w : ℤ) (j : N4) :
    packBank4 x (ibump4 v i₀ j₀ w) j =
      packBank4 x v j + if j₀ = j then w * mon x (indexedWord4 i₀) else 0 := by
  simp only [packBank4, ibump4_cell, add_mul, Finset.sum_add_distrib]
  refine (add_right_inj _).mpr ?_
  by_cases hj : j₀ = j
  · subst hj
    simp only [ite_true, and_true]
    have e (k : N4) : (if i₀ = k then w else 0) * mon x (indexedWord4 k) =
        if k = i₀ then w * mon x (indexedWord4 i₀) else 0 := by
      by_cases h : k = i₀ <;> simp [h, eq_comm (a := i₀)]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp [hj]

theorem packBank4_iadd (x : ℕ → ℤ) (g : ℤ) (v : IntBank4) (t : Term) (ht : permitted4 t.2) (j : N4) :
    packBank4 x (iadd4 g v t) j =
      packBank4 x v j + if index4 t.2.2 = j then g * intWeight t.1 * mon x t.2.1 else 0 := by
  rw [iadd4, packBank4_ibump, index4_correct ht.1 ht.2.1, char_sort]

theorem packBank4_iexpand {α : Type} (cs : List α) (u : Rows) (emit : α → α → List Term)
    (hc : ∀ a ∈ cs, ∀ b ∈ cs, ∀ t ∈ emit a b, permitted4 t.2) (v : IntBank4) (x : ℕ → ℤ) (j : N4) :
    packBank4 x (iexpand4 cs u emit v) j = packBank4 x v j +
      ∑ p : Fin cs.length, ∑ q : Fin cs.length, intGram u p.val q.val *
        ((emit (cs.get p) (cs.get q)).map (fun t =>
          if index4 t.2.2 = j then intWeight t.1 * mon x t.2.1 else 0)).sum := by
  let V := fun b => packBank4 x b j
  have inner (p q : Fin cs.length) (b : IntBank4) :
      V ((emit (cs.get p) (cs.get q)).foldl (iadd4 (intGram u p.val q.val)) b) =
      V b + intGram u p.val q.val * ((emit (cs.get p) (cs.get q)).map (fun t =>
        if index4 t.2.2 = j then intWeight t.1 * mon x t.2.1 else 0)).sum := by
    rw [fold_charge b _ _ V (fun t => intGram u p.val q.val *
          (if index4 t.2.2 = j then intWeight t.1 * mon x t.2.1 else 0))]
    · congr 1
      induction (emit (cs.get p) (cs.get q)) with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons, List.sum_cons, mul_add] at *; rw [ih]
    · intro b' t ht
      rw [show V (iadd4 _ b' t) = V b' + (if index4 t.2.2 = j then intGram u p.val q.val * intWeight t.1 * mon x t.2.1 else 0) from
        packBank4_iadd x _ b' t (hc _ (List.get_mem ..) _ (List.get_mem ..) _ ht) j]
      split_ifs <;> ring
  unfold iexpand4
  change V _ = _
  rw [fold_charge v _ _ V (fun p => ∑ q : Fin cs.length, intGram u p.val q.val *
    ((emit (cs.get p) (cs.get q)).map (fun t =>
      if index4 t.2.2 = j then intWeight t.1 * mon x t.2.1 else 0)).sum)]
  · rw [indexSum]
  · intro b p _
    rw [fold_charge _ _ _ V _ (fun a q _ => inner p q a), indexSum]

/-! ### 5. Entrywise L1 norm bound and radix uniqueness -/

def rowL1Sq (u : Rows) (cols : ℕ) : ℤ :=
  (u.toList.map (fun r => (((List.range cols).map (fun p => |(r[p]?.getD 0)|)).sum) ^ 2)).sum

private theorem list_range_sum_int (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ p : Fin n, f p.val := by
  rw [← Finset.sum_range]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Finset.sum_range_succ, ih]

theorem rowL1Sq_eq (u : Rows) (cols : ℕ) :
    rowL1Sq u cols = ∑ r : Fin u.size, (∑ p : Fin cols, |coord u r.val p.val|) ^ 2 := by
  unfold rowL1Sq
  rw [← List.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro k hk _
    have hk' : k < u.size := by simpa using hk
    simp only [List.getElem_map, List.getElem_ofFn, Array.getElem_toList]
    congr 1
    rw [list_range_sum_int]
    apply Finset.sum_congr rfl; intro p _
    simp [coord, hk']

theorem icell4_abs_iexpand {α : Type} (cs : List α) (u : Rows) (emit : α → α → List Term)
    (v : IntBank4) (W : ℤ) (hW : 0 ≤ W)
    (hw : ∀ a ∈ cs, ∀ b ∈ cs, ((emit a b).map (fun t => |intWeight t.1|)).sum ≤ W) (i j : N4) :
    |icell4 (iexpand4 cs u emit v) i j| ≤ |icell4 v i j| + rowL1Sq u cs.length * W := by
  rw [icell4_iexpand]
  refine (abs_add_le _ _).trans ?_
  gcongr
  have h1 : |∑ p : Fin cs.length, ∑ q : Fin cs.length, intGram u p.val q.val *
      ((emit (cs.get p) (cs.get q)).map (fun t =>
        if index4 t.2.1 = i ∧ index4 t.2.2 = j then intWeight t.1 else 0)).sum| ≤
      ∑ p : Fin cs.length, ∑ q : Fin cs.length, |intGram u p.val q.val| * W := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hts : ∀ ts : List Term,
        |(ts.map (fun t => if index4 t.2.1 = i ∧ index4 t.2.2 = j then intWeight t.1 else 0)).sum| ≤
        (ts.map (fun t => |intWeight t.1|)).sum := by
      intro ts
      induction ts with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        refine (abs_add_le _ _).trans (add_le_add ?_ ih)
        split_ifs <;> simp
    exact (hts _).trans (hw _ (List.get_mem ..) _ (List.get_mem ..))
  refine h1.trans ?_
  simp_rw [← Finset.sum_mul]
  rw [rowL1Sq_eq]
  apply mul_le_mul_of_nonneg_right _ hW
  have h2 : ∑ p : Fin cs.length, ∑ q : Fin cs.length, |intGram u p.val q.val| ≤
      ∑ p : Fin cs.length, ∑ q : Fin cs.length, ∑ r : Fin u.size, |coord u r.val p.val| * |coord u r.val q.val| := by
    apply Finset.sum_le_sum; intro p _
    apply Finset.sum_le_sum; intro q _
    rw [gram_int]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [abs_mul]
  refine h2.trans (le_of_eq ?_)
  calc
    (∑ p : Fin cs.length, ∑ q : Fin cs.length, ∑ r : Fin u.size, |coord u r.val p.val| * |coord u r.val q.val|)
        = ∑ p : Fin cs.length, ∑ r : Fin u.size, ∑ q : Fin cs.length, |coord u r.val p.val| * |coord u r.val q.val| := by
          apply Finset.sum_congr rfl; intro p _; exact Finset.sum_comm
    _ = ∑ r : Fin u.size, ∑ p : Fin cs.length, ∑ q : Fin cs.length, |coord u r.val p.val| * |coord u r.val q.val| :=
          Finset.sum_comm
    _ = ∑ r : Fin u.size, (∑ p : Fin cs.length, |coord u r.val p.val|) ^ 2 := by
          apply Finset.sum_congr rfl; intro r _
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro p _
          rw [Finset.mul_sum]

/-- Largest total weight of one localizer kernel, for each centering multiplicity below three. -/
def maxLFWeight : Bool :=
  (List.range 3).all (fun m => (List.range 10).all (fun a => (List.range 10).all (fun b =>
    decide (((kernelTerms m a b).map (fun t => |intWeight t.1|)).sum ≤ (2 : ℤ) ^ 56))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem maxLFWeight_ok : maxLFWeight = true := by decide +kernel

theorem icell4_abs_cut (m s : ℕ) (u : Rows) (v : IntBank4) (i j : N4) :
    |icell4 (iscatter4 m v ⟨.cut4 s, u⟩) i j| ≤ |icell4 v i j| + rowL1Sq u (cut4Columns s).length * (2 ^ 49) := by
  apply icell4_abs_iexpand _ _ _ _ _ (by positivity)
  intro a _ b _
  simp only [cutTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  decide +kernel

theorem icell4_abs_lf (m : ℕ) (hm : m < 3) (B : Option ℕ) (u : Rows) (v : IntBank4) (i j : N4) :
    |icell4 (iscatter4 m v ⟨.lf4 B, u⟩) i j| ≤ |icell4 v i j| + rowL1Sq u (lfColumns4 B).length * (2 ^ 56) := by
  apply icell4_abs_iexpand _ _ _ _ _ (by positivity)
  intro a ha b hb
  have ha' := (column_bound4 ha).1
  have hb' := (column_bound4 hb).1
  have h0 := List.all_eq_true.mp maxLFWeight_ok m (List.mem_range.mpr hm)
  have h1 := List.all_eq_true.mp h0 a.bin (List.mem_range.mpr ha')
  have h2 := List.all_eq_true.mp h1 b.bin (List.mem_range.mpr hb')
  simpa only [lfTerms, List.map_map, Function.comp_def] using of_decide_eq_true h2

theorem eq_of_pack_eq (v : IntBank4) (tab : Rows)
    (hsym : ∀ i j, icell4 v j i = icell4 v i j)
    (hbndV : ∀ i j, |symInt4 v i j| ≤ 2 ^ 141)
    (hbndT : ∀ i j, |(FortyBoxArray.read tab : Matrix N4 N4 ℤ) i j| ≤ 2 ^ 141)
    (hpack : ∀ j : N4, 2 * packBank4 xField v j =
      ∑ i : N4, (FortyBoxArray.read tab : Matrix N4 N4 ℤ) i j * mon xField (indexedWord4 i)) :
    (FortyBoxArray.read tab : Matrix N4 N4 ℤ) = symInt4 v := by
  apply Matrix.ext; intro i j
  let f : N4 → ℤ := fun k => (FortyBoxArray.read tab : Matrix N4 N4 ℤ) k j - symInt4 v k j
  have hzero : ∑ k : N4, f k * ((2 : ℤ) ^ (143 + 1)) ^ mark4 (indexedWord4 k) = 0 := by
    have heq : ∀ k : N4, f k * ((2 : ℤ) ^ (143 + 1)) ^ mark4 (indexedWord4 k) =
        (FortyBoxArray.read tab : Matrix N4 N4 ℤ) k j * mon xField (indexedWord4 k) -
        2 * (icell4 v k j * mon xField (indexedWord4 k)) := by
      intro k
      simp only [f, symInt4, hsym k j, mon_xField, B]
      ring
    simp_rw [heq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ k : N4, (FortyBoxArray.read tab : Matrix N4 N4 ℤ) k j * mon xField (indexedWord4 k)) -
      2 * packBank4 xField v j = 0
    rw [hpack j, sub_self]
  have hf := Frontier318SparseRadix.zero_of_packed (fun k : N4 => mark4 (indexedWord4 k)) f 143 2513
    mark4_injective mark4_lt (fun k => by
      have h1 := hbndT k j
      have h2 := hbndV k j
      have h3 : |f k| ≤ |(FortyBoxArray.read tab : Matrix N4 N4 ℤ) k j| + |symInt4 v k j| := abs_sub _ _
      linarith [show (2 : ℤ) ^ 115 + 2 ^ 141 < 2 ^ 143 by norm_num]) hzero i
  exact sub_eq_zero.mp hf

/-! ### 6. Bucket partition lemma for O(M) column accumulation -/

def checkBuckets (M : ℕ) (dstArr : Array ℕ) (buckets : Array (Array ℕ)) : Bool :=
  decide (buckets.size = 580) &&
  decide ((buckets.toList.map Array.size).sum = M) &&
  (List.range 580).all (fun j =>
    let b := (buckets[j]?.getD #[]).toList
    decide b.Nodup && b.all (fun p => decide (p < M ∧ (dstArr[p]?.getD 580) = j)))

private theorem fin_sum_array_size {n : ℕ} (buckets : Array (Array ℕ)) (hsz : buckets.size = n) :
    (∑ k : Fin n, (buckets[k.val]?.getD #[]).size) = (buckets.toList.map Array.size).sum := by
  rw [← List.sum_ofFn]
  apply congrArg List.sum; apply List.ext_getElem
  · simp [hsz]
  · intro k hk _
    have hk' : k < buckets.size := by simpa [hsz] using hk
    simp [hk']

theorem bucket_sum_of_check {M : ℕ} (dst : Fin M → N4) (dstArr : Array ℕ)
    (buckets : Array (Array ℕ))
    (hchk : checkBuckets M dstArr buckets = true)
    (hdst : ∀ p : Fin M, dstArr[p.val]?.getD 580 = (dst p).val)
    (val : Fin M → ℤ) (j : N4) :
    (∑ p : Fin M, if dst p = j then val p else 0) =
      ((buckets[j.val]?.getD #[]).toList.map (fun p => if hp : p < M then val ⟨p, hp⟩ else 0)).sum := by
  simp only [checkBuckets, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨hsz, htot⟩, hall⟩
  have hb (k : N4) :
      let b := (buckets[k.val]?.getD #[]).toList
      b.Nodup ∧ ∀ p ∈ b, p < M ∧ dstArr[p]?.getD 580 = k.val :=
    hall k.val (List.mem_range.mpr k.isLt)
  let S : N4 → Finset (Fin M) := fun k =>
    ((buckets[k.val]?.getD #[]).toList.pmap (fun p (hp : p < M) => (⟨p, hp⟩ : Fin M))
      (fun p hp => ((hb k).2 p hp).1)).toFinset
  have hS_nodup (k : N4) :
      ((buckets[k.val]?.getD #[]).toList.pmap (fun p (hp : p < M) => (⟨p, hp⟩ : Fin M))
        (fun p hp => ((hb k).2 p hp).1)).Nodup := by
    refine List.Nodup.pmap ?_ (hb k).1
    intro a _ b _ heq
    exact congrArg Fin.val heq
  have hS_card (k : N4) : (S k).card = (buckets[k.val]?.getD #[]).size := by
    simp [S, List.toFinset_card_of_nodup (hS_nodup k)]
  have hS_sub (k : N4) : S k ⊆ Finset.univ.filter (fun p : Fin M => dst p = k) := by
    intro p hp
    simp only [S, List.mem_toFinset, List.mem_pmap] at hp
    rcases hp with ⟨q, hq, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Fin.ext
    rw [← hdst ⟨q, ((hb k).2 q hq).1⟩]
    exact ((hb k).2 q hq).2
  have hsum_card : ∑ k : N4, (S k).card = M := by
    simp_rw [hS_card]
    rw [fin_sum_array_size buckets hsz, htot]
  have hsum_fib : ∑ k : N4, (Finset.univ.filter (fun p : Fin M => dst p = k)).card = M := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := dst) (s := (Finset.univ : Finset (Fin M)))
      (t := (Finset.univ : Finset N4)) (fun _ _ => Finset.mem_univ _)).symm
  have hcard_eq (k : N4) : (S k).card = (Finset.univ.filter (fun p : Fin M => dst p = k)).card := by
    by_contra hne
    have hlt : (S k).card < (Finset.univ.filter (fun p : Fin M => dst p = k)).card :=
      lt_of_le_of_ne (Finset.card_le_card (hS_sub k)) hne
    have hsum_lt : ∑ r : N4, (S r).card < ∑ r : N4, (Finset.univ.filter (fun p : Fin M => dst p = r)).card :=
      Finset.sum_lt_sum (fun r _ => Finset.card_le_card (hS_sub r)) ⟨k, Finset.mem_univ k, hlt⟩
    omega
  have hSeq : S j = Finset.univ.filter (fun p : Fin M => dst p = j) :=
    Finset.eq_of_subset_of_card_le (hS_sub j) (hcard_eq j).ge
  rw [← Finset.sum_filter, ← hSeq]
  change (S j).sum val = _
  rw [show (S j).sum val = (((buckets[j.val]?.getD #[]).toList.pmap (fun p (hp : p < M) => (⟨p, hp⟩ : Fin M))
      (fun p hp => ((hb j).2 p hp).1)).map val).sum from List.sum_toFinset val (hS_nodup j)]
  apply congrArg List.sum
  rw [List.map_pmap]
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi' : i < (buckets[j.val]?.getD #[]).toList.length := by simpa using hi
    have hp : (buckets[j.val]?.getD #[])[i]'(by simpa using hi') < M := by
      simpa [Array.getElem_toList] using ((hb j).2 _ (List.getElem_mem hi')).1
    simp [hp]

#print axioms mark4_injective
#print axioms packBank4_iexpand
#print axioms icell4_abs_lf
#print axioms eq_of_pack_eq
#print axioms bucket_sum_of_check
end Frontier580Structural
