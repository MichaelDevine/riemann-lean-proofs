/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
The 23 orthogonality relations of the physical residual slopes.
-/
import ClippedComplement

noncomputable section
open scoped BigOperators
open MeasureTheory
namespace FortyBoxSpline

private theorem list_range_to_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem leg_as_sum (j : ℕ) (x : ℝ) :
    legFun j x = ∑ i ∈ Finset.range (j+1), (legA j i : ℝ)*x^i :=
  list_range_to_sum _ _

theorem cont_remnant (k p : ℕ) : Continuous (remnant k p) := by
  unfold remnant low spike
  apply Continuous.sub (by fun_prop)
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_legFun j)

theorem pairing_legendre (f : ℝ → ℝ) (hf : Continuous f) (j : ℕ) :
    pairing f (legFun j) = ∑ i ∈ Finset.range (j+1),
      (legA j i : ℝ)*pairing f (fun x => x^i) := by
  unfold pairing
  simp_rw [leg_as_sum, Finset.mul_sum]
  have eq (i : ℕ) (x : ℝ) : f x * ((legA j i:ℝ)*x^i) =
      (legA j i:ℝ)*(f x*x^i) := by ring
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · intro i _
    exact (show Continuous (fun x => (legA j i:ℝ)*(f x*x^i)) by fun_prop).intervalIntegrable 0 1

private theorem leg_diagonal_nonzero (j : ℕ) : (legA j j : ℝ) ≠ 0 := by
  have hchoose : 0 < (j+j).choose j := Nat.choose_pos (by omega)
  unfold legA
  simp [Nat.ne_of_gt hchoose]

theorem remnant_monomial_zero (k p : ℕ) (hk : k≤20) (j : ℕ) (hj : j<23) :
    pairing (remnant k p) (fun x => x^j) = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hh := remnant_orthogonal k p j hk hj
    rw [pairing_legendre _ (cont_remnant k p), Finset.sum_range_succ] at hh
    have hs : (∑ i ∈ Finset.range j, (legA j i:ℝ)*pairing (remnant k p) (fun x => x^i))=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hij := Finset.mem_range.mp hi
      rw [ih i hij (by omega), mul_zero]
    rw [hs,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left (leg_diagonal_nonzero j)

end FortyBoxSpline
end
