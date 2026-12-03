/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

open scoped BigOperators

namespace FortyBoxMarked

variable {ι : Type*} [DecidableEq ι]

/-- Two labelled marks occupy distinct primes, including when their two
weight functions agree. -/
noncomputable def orderedPair (S : Finset ι) (f g : ι → ℝ) : ℝ :=
  ∑ i ∈ S, f i * ∑ j ∈ S.erase i, g j

theorem orderedPair_diagonal (S : Finset ι) (f g : ι → ℝ) :
    orderedPair S f g + ∑ i ∈ S, f i * g i =
      (∑ i ∈ S, f i) * (∑ j ∈ S, g j) := by
  unfold orderedPair
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.add_sum_erase S g hi]
  ring

/-- Splitting an ordered pair of marks between shared and free primes
retains both orderings of the single-shared case. -/
theorem orderedPair_union {A B : Finset ι} (h : Disjoint A B) (f g : ι → ℝ) :
    orderedPair (A ∪ B) f g =
      orderedPair A f g + (∑ i ∈ A, f i) * (∑ j ∈ B, g j) +
        (∑ i ∈ A, g i) * (∑ j ∈ B, f j) + orderedPair B f g := by
  have e (S : Finset ι) : orderedPair S f g =
      (∑ i ∈ S, f i) * (∑ i ∈ S, g i) - ∑ i ∈ S, f i * g i :=
    eq_sub_of_add_eq (orderedPair_diagonal S f g)
  rw [e (A ∪ B), e A, e B]
  simp only [Finset.sum_union h]
  ring

end FortyBoxMarked
