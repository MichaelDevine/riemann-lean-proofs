/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Pointwise algebra of the forward (non-Hermitian) pairing of word values on the 580 words.
   At any field of letter values, the value of a word is the product of its letters, so
   `Re (A_u * A_v)` depends only on the multiset of letters of `u ++ v`, equals the Hermitian
   entry of the product word against the empty word when that word is among the 580, and
   combines with the Hermitian pairing `Re (A_u * conj A_v)` into `2 Re A_u Re A_v` and
   `2 Im A_u Im A_v`. Consequence: a pair of real matrices `(S, W)` with `S + W` positive
   semidefinite and `S - W` positive semidefinite on vectors vanishing at the empty word pairs
   nonnegatively with the Hermitian and forward entries at every point. No analysis is used. -/
import Frontier580Windows
noncomputable section
open Distinct67 FrontierWords
open scoped BigOperators
namespace Frontier580
open Frontier318 (RawWord sorted value)

/-- Hermitian pairing of two word values, `Re (A_u * conj A_v)`. -/
def hermW (L : ℕ → ℂ) (u v : RawWord) : ℝ := (value L u * star (value L v)).re
/-- Forward pairing of two word values, `Re (A_u * A_v)`. -/
def fwdW (L : ℕ → ℂ) (u v : RawWord) : ℝ := (value L u * value L v).re

theorem value_nil (L : ℕ → ℂ) : value L [] = 1 := by simp [value]

theorem value_append (L : ℕ → ℂ) (u v : RawWord) : value L (u ++ v) = value L u * value L v := by
  simp [value]

theorem value_perm (L : ℕ → ℂ) {u v : RawWord} (h : u.Perm v) : value L u = value L v :=
  (h.map L).prod_eq

theorem value_sorted (L : ℕ → ℂ) (u : RawWord) : value L (sorted u) = value L u :=
  value_perm L (List.mergeSort_perm u _)

theorem fwdW_eq_append (L : ℕ → ℂ) (u v : RawWord) : fwdW L u v = (value L (u ++ v)).re := by
  rw [fwdW, value_append]

/-- The forward entry depends only on the product class. -/
theorem fwdW_class (L : ℕ → ℂ) {u v u' v' : RawWord} (h : (u ++ v).Perm (u' ++ v')) :
    fwdW L u v = fwdW L u' v' := by
  rw [fwdW_eq_append, fwdW_eq_append, value_perm L h]

theorem hermW_nil (L : ℕ → ℂ) (u : RawWord) : hermW L u [] = (value L u).re := by
  simp [hermW, value_nil]

/-- For a pair whose product word is among the 580 words, the forward entry is the Hermitian
entry of the product word against the empty word. -/
theorem fwdW_indexed (L : ℕ → ℂ) (u v : RawWord) (hl : u.length + v.length ≤ 4)
    (hc : cost u + cost v ≤ 10) :
    fwdW L u v = hermW L (indexedWord4 (index4 (u ++ v))) (indexedWord4 0) := by
  have hl' : (u ++ v).length ≤ 4 := by simpa using hl
  have hc' : cost (u ++ v) ≤ 10 := by simpa [cost, List.map_append, List.sum_append] using hc
  rw [index4_correct hl' hc', indexedWord4_zero, hermW_nil, value_sorted, fwdW_eq_append]

theorem herm_add_fwd (L : ℕ → ℂ) (u v : RawWord) :
    hermW L u v + fwdW L u v = 2 * ((value L u).re * (value L v).re) := by
  simp [hermW, fwdW, Complex.mul_re]; ring

theorem herm_sub_fwd (L : ℕ → ℂ) (u v : RawWord) :
    hermW L u v - fwdW L u v = 2 * ((value L u).im * (value L v).im) := by
  simp [hermW, fwdW, Complex.mul_re]; ring

/-- The pointwise cone. If `S + W` is positive semidefinite and `S - W` is positive semidefinite on
vectors that vanish at the empty word, then `∑ S N + W B ≥ 0` at every field of letter values,
where `N` is the Hermitian and `B` the forward pairing of the 580 word values. -/
theorem forward_pointwise (L : ℕ → ℂ) (S W : Matrix N4 N4 ℝ)
    (hP : ∀ x : N4 → ℝ, 0 ≤ ∑ i, ∑ j, (S i j + W i j) * (x i * x j))
    (hQ : ∀ y : N4 → ℝ, y 0 = 0 → 0 ≤ ∑ i, ∑ j, (S i j - W i j) * (y i * y j)) :
    0 ≤ ∑ i, ∑ j, (S i j * hermW L (indexedWord4 i) (indexedWord4 j) +
      W i j * fwdW L (indexedWord4 i) (indexedWord4 j)) := by
  let x : N4 → ℝ := fun i => (value L (indexedWord4 i)).re
  let y : N4 → ℝ := fun i => (value L (indexedWord4 i)).im
  have hy0 : y 0 = 0 := by simp [y, indexedWord4_zero, value_nil]
  have e : (∑ i, ∑ j, (S i j * hermW L (indexedWord4 i) (indexedWord4 j) +
      W i j * fwdW L (indexedWord4 i) (indexedWord4 j))) =
      (∑ i, ∑ j, (S i j + W i j) * (x i * x j)) + ∑ i, ∑ j, (S i j - W i j) * (y i * y j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have a : hermW L (indexedWord4 i) (indexedWord4 j) + fwdW L (indexedWord4 i) (indexedWord4 j) =
        2 * (x i * x j) := herm_add_fwd L (indexedWord4 i) (indexedWord4 j)
    have b : hermW L (indexedWord4 i) (indexedWord4 j) - fwdW L (indexedWord4 i) (indexedWord4 j) =
        2 * (y i * y j) := herm_sub_fwd L (indexedWord4 i) (indexedWord4 j)
    have hN : hermW L (indexedWord4 i) (indexedWord4 j) = x i * x j + y i * y j := by linarith
    have hB : fwdW L (indexedWord4 i) (indexedWord4 j) = x i * x j - y i * y j := by linarith
    rw [hN, hB]; ring
  rw [e]
  exact add_nonneg (hP x) (hQ y hy0)

#print axioms fwdW_class
#print axioms fwdW_indexed
#print axioms forward_pointwise
end Frontier580
end
