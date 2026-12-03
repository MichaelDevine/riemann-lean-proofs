-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import Mathlib

namespace ZenodoM20

/-- Nat-indexed recursion is used only in the finite, kernel-reduced checks.
Its interface is the ordinary sum over Fin n. -/
def sums {α : Type*} [AddZeroClass α] (f : Nat → α) : Nat → α
  | 0 => 0
  | n+1 => sums f n + f n

theorem sums_eq {α : Type*} [AddCommMonoid α] (f : Nat → α) (n : Nat) :
    sums f n = ∑ k : Fin n, f k.val := by
  induction n with
  | zero => simp [sums]
  | succ n ih => simp [sums, Fin.sum_univ_castSucc, ih]

end ZenodoM20
