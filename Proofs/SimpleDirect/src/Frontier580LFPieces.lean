/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Kernel term splitting and the four abstract piece sums of the LF block checker.
   Degree-four port (580 words) of part of `FrontierPriceLF`. -/
import Frontier580LFTrees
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

/-! ### 3. Kernel term splitting and abstract 4-piece sum lemmas -/

theorem lf_kernel_split (m : ℕ) (cp cq : Column) (hp : cp.bin < 10) (hq : cq.bin < 10) (j : N4) :
    ((lfTerms m cp cq).map (fun t => if index4 t.2.2 = j then intWeight t.1 * mon xField t.2.1 else 0)).sum =
      (if index4 (wordPair cp cq).2 = j then kxVal m cp.bin cq.bin * mon xField (wordPair cp cq).1 else 0) +
      (if cp.bin ≤ cq.bin then
        ∑ c : Fin 20, if index4 (c.val :: (wordPair cp cq).2) = j then
          tapWt (cq.bin - cp.bin) c.val * mon xField (wordPair cp cq).1 else 0
       else 0) := by
  simp only [lfTerms, kernelTerms, Nat.cast_ofNat, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, List.map_map, Function.comp_def]
  generalize wordPair cp cq = wp
  have h1 : (if index4 (plusPair ([], []) wp).2 = j then
      intWeight ((if cp.bin = cq.bin then (10 : ℚ) / FrontierWords.psi else 0) - (m : ℚ)) * mon xField (plusPair ([], []) wp).1 else 0) +
      ((directed cp.bin cq.bin).map (fun t =>
        if index4 (plusPair t.2 wp).2 = j then intWeight t.1 * mon xField (plusPair t.2 wp).1 else 0)).sum =
      if index4 wp.2 = j then kxVal m cp.bin cq.bin * mon xField wp.1 else 0 := by
    have hdir : ((directed cp.bin cq.bin).map (fun t =>
        if index4 (plusPair t.2 wp).2 = j then intWeight t.1 * mon xField (plusPair t.2 wp).1 else 0)).sum =
        if index4 wp.2 = j then ((directed cp.bin cq.bin).map (fun t => intWeight t.1 * mon xField t.2.1)).sum * mon xField wp.1 else 0 := by
      unfold directed
      split_ifs with hle hj
      · simp only [List.map_map, Function.comp_def, plusPair, List.nil_append, hj, ite_true, mon_append]
        induction (taps (cp.bin - cq.bin)) with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_mul, mul_assoc] at ih ⊢; rw [ih]
      · simp only [List.map_map, Function.comp_def, plusPair, List.nil_append, hj, ite_false]
        simp
      · simp
      · simp
    rw [hdir]
    simp only [plusPair, List.nil_append, kxVal]
    by_cases h : index4 wp.2 = j
    · simp only [h, ite_true]; ring
    · simp only [h, ite_false, add_zero]
  rw [h1]
  congr 1
  unfold directed
  split_ifs with hle
  · simp only [List.map_map, Function.comp_def, swap, plusPair, List.nil_append, List.cons_append]
    have htap := taps_sum_by_letter (cq.bin - cp.bin) (by omega)
      (fun c => if index4 (c :: wp.2) = j then mon xField wp.1 else 0)
    have hl : ((taps (cq.bin - cp.bin)).map (fun x =>
        if index4 (x.1 :: wp.2) = j then intWeight x.2 * mon xField wp.1 else 0)).sum =
        ((taps (cq.bin - cp.bin)).map (fun x =>
          intWeight x.2 * (if index4 (x.1 :: wp.2) = j then mon xField wp.1 else 0))).sum := by
      congr 1; apply List.map_congr_left; intro x _; split_ifs <;> ring
    refine hl.trans (htap.trans ?_)
    apply Finset.sum_congr rfl; intro c _; split_ifs <;> ring
  · simp

def lfPairTerm (m : ℕ) (g : ℤ) (cp cq : Column) (j : N4) : ℤ :=
  g * ((lfTerms m cp cq).map (fun t => if index4 t.2.2 = j then intWeight t.1 * mon xField t.2.1 else 0)).sum

theorem lf_piece_ha_eq (m : ℕ) {cols : ℕ} (g : Fin cols → Fin cols → ℤ)
    (binOf : Fin cols → Fin 10) (antiOf : Fin cols → Bool) (wOf : Fin cols → RawWord)
    (shaVal : Fin 10 → Fin 10 → ℤ)
    (hsha : ∀ a b : Fin 10, shaVal a b =
      ∑ p : Fin cols, ∑ q : Fin cols,
        if ((binOf p).val = a.val ∧ antiOf p = false) ∧ ((binOf q).val = b.val ∧ antiOf q = true) then
          g p q * (mon xField (wOf p) * mon xField (wOf q)) else 0)
    (j : N4) :
    (∑ p : Fin cols, ∑ q : Fin cols,
      if antiOf p = false ∧ antiOf q = true then
        lfPairTerm m (g p q) ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ j
      else 0) =
    ∑ a : Fin 10, ∑ b : Fin 10, shaVal a b *
      ((if index4 [] = j then kxVal m a.val b.val else 0) +
       (if a.val ≤ b.val then ∑ c : Fin 20, if index4 [c.val] = j then tapWt (b.val - a.val) c.val else 0 else 0)) := by
  simp_rw [hsha, Finset.sum_mul]
  trans (∑ p : Fin cols, ∑ q : Fin cols, ∑ a : Fin 10, ∑ b : Fin 10,
      (if ((binOf p).val = a.val ∧ antiOf p = false) ∧ ((binOf q).val = b.val ∧ antiOf q = true) then
        g p q * (mon xField (wOf p) * mon xField (wOf q)) else 0) *
      ((if index4 [] = j then kxVal m a.val b.val else 0) +
       (if a.val ≤ b.val then ∑ c : Fin 20, if index4 [c.val] = j then tapWt (b.val - a.val) c.val else 0 else 0)))
  · apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro q _
    by_cases h : antiOf p = false ∧ antiOf q = true
    · rw [if_pos h]
      unfold lfPairTerm
      rw [lf_kernel_split m _ _ (binOf p).isLt (binOf q).isLt j]
      have hwp : wordPair ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ =
          (wOf p ++ wOf q, []) := by
        simp [wordPair, normal, swap, plusPair, h.1, h.2]
      rw [hwp]; simp only [mon_append]
      symm
      rw [Finset.sum_eq_single (binOf p) (fun a _ ha => by
            apply Finset.sum_eq_zero; intro b _
            have hne : (binOf p).val ≠ a.val := fun e => ha (Fin.ext e.symm)
            simp [hne])
          (fun ha => absurd (Finset.mem_univ _) ha)]
      rw [Finset.sum_eq_single (binOf q) (fun b _ hb => by
            have hne : (binOf q).val ≠ b.val := fun e => hb (Fin.ext e.symm)
            simp [hne])
          (fun hb => absurd (Finset.mem_univ _) hb)]
      simp only [h.1, h.2, and_self, ite_true, mul_add]
      congr 1
      · split_ifs <;> ring
      · split_ifs with hle
        · rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; split_ifs <;> ring
        · simp
    · rw [if_neg h]; symm
      apply Finset.sum_eq_zero; intro a _; apply Finset.sum_eq_zero; intro b _
      have hne : ¬(((binOf p).val = a.val ∧ antiOf p = false) ∧ ((binOf q).val = b.val ∧ antiOf q = true)) :=
        fun hh => h ⟨hh.1.2, hh.2.2⟩
      simp [hne]
  · trans (∑ p : Fin cols, ∑ a : Fin 10, ∑ q : Fin cols, ∑ b : Fin 10,
        (if ((binOf p).val = a.val ∧ antiOf p = false) ∧ ((binOf q).val = b.val ∧ antiOf q = true) then
          g p q * (mon xField (wOf p) * mon xField (wOf q)) else 0) *
        ((if index4 [] = j then kxVal m a.val b.val else 0) +
         (if a.val ≤ b.val then ∑ c : Fin 20, if index4 [c.val] = j then tapWt (b.val - a.val) c.val else 0 else 0)))
    · apply Finset.sum_congr rfl; intro p _; exact Finset.sum_comm
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
    trans (∑ p : Fin cols, ∑ b : Fin 10, ∑ q : Fin cols,
        (if ((binOf p).val = a.val ∧ antiOf p = false) ∧ ((binOf q).val = b.val ∧ antiOf q = true) then
          g p q * (mon xField (wOf p) * mon xField (wOf q)) else 0) *
        ((if index4 [] = j then kxVal m a.val b.val else 0) +
         (if a.val ≤ b.val then ∑ c : Fin 20, if index4 [c.val] = j then tapWt (b.val - a.val) c.val else 0 else 0)))
    · apply Finset.sum_congr rfl; intro p _; exact Finset.sum_comm
    exact Finset.sum_comm

theorem lf_piece_hh_eq (m : ℕ) {cols : ℕ} (g : Fin cols → Fin cols → ℤ)
    (binOf : Fin cols → Fin 10) (antiOf : Fin cols → Bool) (wOf : Fin cols → RawWord)
    (dotHx : Fin 10 → Fin cols → ℤ)
    (hdot : ∀ a : Fin 10, ∀ q : Fin cols, dotHx a q =
      ∑ p : Fin cols, if (binOf p).val = a.val ∧ antiOf p = false then g p q * mon xField (wOf p) else 0)
    (j : N4) :
    (∑ p : Fin cols, ∑ q : Fin cols,
      if antiOf p = false ∧ antiOf q = false then
        lfPairTerm m (g p q) ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ j
      else 0) =
    ∑ q : Fin cols,
      if antiOf q = false then
        (if index4 (wOf q) = j then ∑ a : Fin 10, kxVal m a.val (binOf q).val * dotHx a q else 0) +
        (∑ c : Fin 20, if index4 (c.val :: wOf q) = j then
          ∑ a : Fin 10, (if a.val ≤ (binOf q).val then tapWt ((binOf q).val - a.val) c.val * dotHx a q else 0)
         else 0)
      else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro q _
  by_cases hq : antiOf q = false
  · have hstep (p : Fin cols) :
        (if antiOf p = false ∧ antiOf q = false then
          lfPairTerm m (g p q) ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ j else 0) =
        (if index4 (wOf q) = j then
          if antiOf p = false then g p q * kxVal m (binOf p).val (binOf q).val * mon xField (wOf p) else 0 else 0) +
        (∑ c : Fin 20, if index4 (c.val :: wOf q) = j then
          if antiOf p = false ∧ (binOf p).val ≤ (binOf q).val then
            g p q * tapWt ((binOf q).val - (binOf p).val) c.val * mon xField (wOf p) else 0 else 0) := by
      by_cases hp : antiOf p = false
      · rw [if_pos ⟨hp, hq⟩]; unfold lfPairTerm
        rw [lf_kernel_split m _ _ (binOf p).isLt (binOf q).isLt j]
        have hwp : wordPair ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ = (wOf p, wOf q) := by
          simp [wordPair, normal, swap, plusPair, hp, hq]
        rw [hwp]; simp only [hp, true_and, mul_add]
        congr 1
        · split_ifs <;> ring
        · split_ifs with hle
          · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; split_ifs <;> ring
          · rw [mul_zero]; symm; apply Finset.sum_eq_zero; intro c _; simp
      · simp [hp]
    rw [if_pos hq]
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    · split_ifs
      · simp_rw [hdot, Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _
        symm
        rw [Finset.sum_eq_single (binOf p)
            (fun a _ ha => by
              have hne : (binOf p).val ≠ a.val := fun e => ha (Fin.ext e.symm)
              simp [hne])
            (fun ha => absurd (Finset.mem_univ _) ha)]
        by_cases hp : antiOf p = false
        · simp only [hp, and_self, ite_true]; ring
        · simp [hp]
      · simp
    · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c _
      split_ifs
      · simp_rw [hdot, Finset.mul_sum]
        trans (∑ a : Fin 10, ∑ p : Fin cols,
            if a.val ≤ (binOf q).val then
              if (binOf p).val = a.val ∧ antiOf p = false then
                tapWt ((binOf q).val - a.val) c.val * (g p q * mon xField (wOf p)) else 0 else 0)
        · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p _
          rw [Finset.sum_eq_single (binOf p)
              (fun a _ ha => by
                have hne : (binOf p).val ≠ a.val := fun e => ha (Fin.ext e.symm)
                simp [hne])
              (fun ha => absurd (Finset.mem_univ _) ha)]
          by_cases hle : (binOf p).val ≤ (binOf q).val <;> by_cases hp : antiOf p = false
          · simp only [hle, hp, and_self, ite_true]; ring
          · simp [hle, hp]
          · simp [hle, hp]
          · simp [hle, hp]
        · apply Finset.sum_congr rfl; intro a _
          split_ifs
          · apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring
          · simp
      · simp
  · simp [hq]

theorem lf_piece_aa_eq (m : ℕ) {cols : ℕ} (g : Fin cols → Fin cols → ℤ)
    (binOf : Fin cols → Fin 10) (antiOf : Fin cols → Bool) (wOf : Fin cols → RawWord)
    (dotAx : Fin 10 → Fin cols → ℤ)
    (hdot : ∀ b : Fin 10, ∀ p : Fin cols, dotAx b p =
      ∑ q : Fin cols, if (binOf q).val = b.val ∧ antiOf q = true then g p q * mon xField (wOf q) else 0)
    (j : N4) :
    (∑ p : Fin cols, ∑ q : Fin cols,
      if antiOf p = true ∧ antiOf q = true then
        lfPairTerm m (g p q) ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ j
      else 0) =
    ∑ p : Fin cols,
      if antiOf p = true then
        (if index4 (wOf p) = j then ∑ b : Fin 10, kxVal m (binOf p).val b.val * dotAx b p else 0) +
        (∑ c : Fin 20, if index4 (c.val :: wOf p) = j then
          ∑ b : Fin 10, (if (binOf p).val ≤ b.val then tapWt (b.val - (binOf p).val) c.val * dotAx b p else 0)
         else 0)
      else 0 := by
  apply Finset.sum_congr rfl; intro p _
  by_cases hp : antiOf p = true
  · have hstep (q : Fin cols) :
        (if antiOf p = true ∧ antiOf q = true then
          lfPairTerm m (g p q) ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ j else 0) =
        (if index4 (wOf p) = j then
          if antiOf q = true then g p q * kxVal m (binOf p).val (binOf q).val * mon xField (wOf q) else 0 else 0) +
        (∑ c : Fin 20, if index4 (c.val :: wOf p) = j then
          if antiOf q = true ∧ (binOf p).val ≤ (binOf q).val then
            g p q * tapWt ((binOf q).val - (binOf p).val) c.val * mon xField (wOf q) else 0 else 0) := by
      by_cases hq : antiOf q = true
      · rw [if_pos ⟨hp, hq⟩]; unfold lfPairTerm
        rw [lf_kernel_split m _ _ (binOf p).isLt (binOf q).isLt j]
        have hwp : wordPair ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ = (wOf q, wOf p) := by
          simp [wordPair, normal, swap, plusPair, hp, hq]
        rw [hwp]; simp only [hq, true_and, mul_add]
        congr 1
        · split_ifs <;> ring
        · split_ifs with hle
          · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; split_ifs <;> ring
          · rw [mul_zero]; symm; apply Finset.sum_eq_zero; intro c _; simp
      · simp [hq]
    rw [if_pos hp]
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    · split_ifs
      · simp_rw [hdot, Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro q _
        symm
        rw [Finset.sum_eq_single (binOf q)
            (fun b _ hb => by
              have hne : (binOf q).val ≠ b.val := fun e => hb (Fin.ext e.symm)
              simp [hne])
            (fun hb => absurd (Finset.mem_univ _) hb)]
        by_cases hq : antiOf q = true
        · simp only [hq, and_self, ite_true]; ring
        · simp [hq]
      · simp
    · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c _
      split_ifs
      · simp_rw [hdot, Finset.mul_sum]
        trans (∑ b : Fin 10, ∑ q : Fin cols,
            if (binOf p).val ≤ b.val then
              if (binOf q).val = b.val ∧ antiOf q = true then
                tapWt (b.val - (binOf p).val) c.val * (g p q * mon xField (wOf q)) else 0 else 0)
        · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q _
          rw [Finset.sum_eq_single (binOf q)
              (fun b _ hb => by
                have hne : (binOf q).val ≠ b.val := fun e => hb (Fin.ext e.symm)
                simp [hne])
              (fun hb => absurd (Finset.mem_univ _) hb)]
          by_cases hle : (binOf p).val ≤ (binOf q).val <;> by_cases hq : antiOf q = true
          · simp only [hle, hq, and_self, ite_true]; ring
          · simp [hle, hq]
          · simp [hle, hq]
          · simp [hle, hq]
        · apply Finset.sum_congr rfl; intro b _
          split_ifs
          · apply Finset.sum_congr rfl; intro q _; split_ifs <;> ring
          · simp
      · simp
  · simp [hp]

theorem lf_piece_ah_eq (m : ℕ) {cols : ℕ} (g : Fin cols → Fin cols → ℤ)
    (binOf : Fin cols → Fin 10) (antiOf : Fin cols → Bool) (wOf : Fin cols → RawWord)
    (j : N4) :
    (∑ p : Fin cols, ∑ q : Fin cols,
      if antiOf p = true ∧ antiOf q = false then
        lfPairTerm m (g p q) ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ j
      else 0) =
    ∑ p : Fin cols, ∑ q : Fin cols,
      if antiOf p = true ∧ antiOf q = false then
        (if index4 (wOf p ++ wOf q) = j then kxVal m (binOf p).val (binOf q).val * g p q else 0) +
        (if (binOf p).val ≤ (binOf q).val then
          ∑ c : Fin 20, if index4 (c.val :: (wOf p ++ wOf q)) = j then
            tapWt ((binOf q).val - (binOf p).val) c.val * g p q else 0
         else 0)
      else 0 := by
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _
  by_cases h : antiOf p = true ∧ antiOf q = false
  · rw [if_pos h, if_pos h]; unfold lfPairTerm
    rw [lf_kernel_split m _ _ (binOf p).isLt (binOf q).isLt j]
    have hwp : wordPair ⟨(binOf p).val, antiOf p, wOf p⟩ ⟨(binOf q).val, antiOf q, wOf q⟩ =
        ([], wOf p ++ wOf q) := by
      simp [wordPair, normal, swap, plusPair, h.1, h.2]
    rw [hwp]
    simp only [mon, List.map_nil, List.prod_nil, mul_one, mul_add]
    congr 1
    · split_ifs <;> ring
    · split_ifs with hle
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; split_ifs <;> ring
      · simp
  · simp [h]

#print axioms lf_kernel_split
end FrontierPriceLF4
