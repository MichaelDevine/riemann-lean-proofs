/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Frontier318Linear
import Frontier318Price
namespace Frontier318Finite
open scoped BigOperators
private theorem list_dot (n : ℕ) (a b : List ℤ) :
    Frontier318Linear.listScalar n a b =
      ∑i∈Finset.range n,(a[i]?).getD 0*(b[i]?).getD 0 := by
  induction n generalizing a b with
  | zero=>simp [Frontier318Linear.listScalar]
  | succ n ih=>
    cases a <;> cases b <;> simp [Frontier318Linear.listScalar,Finset.sum_range_succ',ih,add_comm]
theorem scalar_linear (a b : Array ℤ) (n : ℕ) :
    Frontier318Linear.scalar a b n=Frontier318Dot.scalar a b n := by
  rw [scalar_eq]
  simp only [Frontier318Linear.scalar,list_dot,Array.getElem?_toList,Frontier318Dot.item]
theorem prefix_linear (a b : Frontier318Linear.Rows) (cols k : ℕ) :
    Frontier318Linear.prefixSum a b cols k=Frontier318Dot.prefixSum a b cols k := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [Frontier318Linear.prefixSum,Frontier318Dot.prefixSum,ih,scalar_linear]; rfl
end Frontier318Finite
