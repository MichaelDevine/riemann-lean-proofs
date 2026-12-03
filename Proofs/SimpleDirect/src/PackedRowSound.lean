/- Michael Devine <mike@circumjovial.com> · https://circumjovial.com
   Exact packed equality of bounded signed integer matrix rows.
   Used to price a block of coefficient products with one integer dot.
   SPDX-License-Identifier: Apache-2.0 -/
import Mathlib

namespace PackedRows
open scoped BigOperators

def pack (base : ℤ) (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => f n + base * pack base f n

/-- Signed digits in the same half-open interval of length base are recoverable,
including digits below zero. Every input is deterministic. -/
theorem injective_block {base bias : ℤ} (hb : 0 < base) (f g : ℕ → ℤ) (n : ℕ)
    (hf : ∀ j < n, 0 ≤ f j + bias ∧ f j + bias < base)
    (hg : ∀ j < n, 0 ≤ g j + bias ∧ g j + bias < base)
    (h : pack base f n = pack base g n) : ∀ j < n, f j = g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := congrArg (fun z : ℤ => (z+bias) % base) h
    have mod (a v : ℤ) : (a + base*v + bias) % base = (a+bias) % base := by
      rw [show a+base*v+bias = (a+bias)+base*v by ring, Int.add_mul_emod_self_left]
    simp only [pack, mod] at e
    rw [Int.emod_eq_of_lt (hf n (by omega)).1 (hf n (by omega)).2,
      Int.emod_eq_of_lt (hg n (by omega)).1 (hg n (by omega)).2] at e
    have hl : f n = g n := by omega
    have rest : pack base f n = pack base g n := by
      change f n + base * pack base f n = g n + base * pack base g n at h
      rw [hl] at h
      exact mul_left_cancel₀ (ne_of_gt hb) (add_left_cancel h)
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj | rfl
    · exact ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega)) rest j hj
    · exact hl

theorem pack_product (base : ℤ) (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ) (k n : ℕ) :
    pack base (fun j => ∑ i ∈ Finset.range k, a i*b i j) n =
    ∑ i ∈ Finset.range k, a i * pack base (b i) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, ih, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- A single checked packed identity covers every output in the block.
The uniform input envelope controls the result range without recomputing
individual dot products. -/
theorem verify_product {base bias : ℤ} (hb : 0 < base) (a : ℕ → ℤ)
    (b : ℕ → ℕ → ℤ) (out : ℕ → ℤ) (k n : ℕ) (m : ℤ) (hm : 0 ≤ m)
    (hinput : ∀ i < k, ∀ j < n, |b i j| ≤ m)
    (hbound : (∑ i ∈ Finset.range k, |a i|) * m ≤ bias) (hbase : 2*bias < base)
    (hout : ∀ j < n, 0 ≤ out j + bias ∧ out j + bias < base)
    (check : (∑ i ∈ Finset.range k, a i * pack base (b i) n) = pack base out n) :
    ∀ j < n, (∑ i ∈ Finset.range k, a i * b i j) = out j := by
  apply injective_block hb _ out n _ hout ((pack_product base a b k n).trans check)
  intro j hj
  have h : |∑ i ∈ Finset.range k, a i*b i j| ≤ bias := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _) 
    apply le_trans _ hbound
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hinput i (Finset.mem_range.mp hi) j hj) (abs_nonneg _)
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> omega

#print axioms verify_product
end PackedRows
