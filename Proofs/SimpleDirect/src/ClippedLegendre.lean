/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Exact normalization and orthogonality of the 23 low slope directions.
-/
import ClippedTableBridge

noncomputable section
open MeasureTheory
namespace FortyBoxSpline
open M40Clipped

def legA (j i : ℕ) : ℚ :=
  (-1:ℚ)^(j-i) * (j.choose i : ℚ) * ((j+i).choose i : ℚ)

def legFun (j : ℕ) (x : ℝ) : ℝ :=
  ((List.range (j+1)).map fun i => (legA j i : ℝ)*x^i).sum

def monLeg (j r : ℕ) : ℚ :=
  ((List.range (j+1)).map fun i => legA j i/((r:ℚ)+i+1)).sum

def legLeg (i j : ℕ) : ℚ :=
  ((List.range (j+1)).map fun t => legA j t * monLeg i t).sum

/-- Only the lower-triangular monomial moments need checking. The physical
Gram symmetry fills the other half without a second rational summation. -/
def correctMonomials : Bool :=
  (List.range 23).all fun i =>
    ((List.range i).all fun t => decide (monLeg i t=0)) &&
      decide (legA i i*monLeg i i=1/(2*(i:ℚ)+1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem correctMonomials_true : correctMonomials=true := by decide +kernel

private theorem lower_moments (i : ℕ) (hi : i < 23) :
    (∀ t < i, monLeg i t=0) ∧ legA i i*monLeg i i=1/(2*(i:ℚ)+1) := by
  have h := List.all_eq_true.mp correctMonomials_true i (List.mem_range.mpr hi)
  have splitAnd (a b : Bool) (he : (a && b)=true) : a=true ∧ b=true := by
    cases a <;> cases b <;> simp_all
  obtain ⟨lo,di⟩ := splitAnd _ _ h
  exact ⟨fun t ht => of_decide_eq_true (List.all_eq_true.mp lo t (List.mem_range.mpr ht)),
    of_decide_eq_true di⟩

private theorem range_as_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem lowGramBelow (i j : ℕ) (hi : i < 23) (hj : j ≤ i) :
    legLeg i j = if i=j then 1/(2*(i:ℚ)+1) else 0 := by
  obtain ⟨lo,di⟩ := lower_moments i hi
  unfold legLeg
  rw [range_as_sum,Finset.sum_range_succ]
  have hz : (∑ t ∈ Finset.range j, legA j t*monLeg i t)=0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [lo t (lt_of_lt_of_le (Finset.mem_range.mp ht) hj),mul_zero]
  rw [hz,zero_add]
  by_cases he : i=j
  · subst j
    simpa using di
  · simp [he,lo j (by omega)]

private theorem polyFun_cont (a : ℕ → ℚ) (l : List ℕ) :
    Continuous (fun x : ℝ => (l.map fun i => (a i:ℝ)*x^i).sum) := by
  induction l with
  | nil => exact continuous_const
  | cons k l ih =>
    simp only [List.map_cons,List.sum_cons]
    fun_prop

private theorem linear_moments (g : ℝ → ℝ) (hg : Continuous g) (m : ℕ → ℚ)
    (hm : ∀ j, (∫ x in (0:ℝ)..1, g x*x^j)=(m j:ℝ)) (l : List ℕ) (a : ℕ → ℚ) :
    (∫ x in (0:ℝ)..1, g x*(l.map fun i => (a i:ℝ)*x^i).sum) =
      ((l.map fun i => a i*m i).sum : ℚ) := by
  induction l with
  | nil => simp
  | cons h l ih =>
    have hcont := polyFun_cont a l
    simp only [List.map_cons,List.sum_cons]
    have eq : (fun x : ℝ => g x*((a h:ℝ)*x^h+(l.map fun i => (a i:ℝ)*x^i).sum)) =
       fun x => (a h:ℝ)*(g x*x^h) + g x*(l.map fun i => (a i:ℝ)*x^i).sum := by
      funext x
      ring
    have hcA : Continuous (fun x : ℝ => (a h:ℝ)*(g x*x^h)) := by fun_prop
    have hcB : Continuous (fun x : ℝ => g x*(l.map fun i => (a i:ℝ)*x^i).sum) := by fun_prop
    rw [eq,intervalIntegral.integral_add (hcA.intervalIntegrable 0 1)
      (hcB.intervalIntegrable 0 1), intervalIntegral.integral_const_mul,hm,ih]
    push_cast
    ring

theorem clipped_leg (k p j : ℕ) (hk : k≤20) :
    (∫ x in (0:ℝ)..1, (max ((endpoint k : ℝ)-x) 0)^(p+1)*legFun j x) =
      (legCoefficient k (p+1) j : ℝ) := by
  unfold legFun legCoefficient
  apply linear_moments _ (by fun_prop)
  intro t
  exact raw_monomial k t p hk

theorem mono_leg (j r : ℕ) :
    (∫ x in (0:ℝ)..1, x^r*legFun j x) = (monLeg j r : ℝ) := by
  unfold legFun monLeg
  have hm (i : ℕ) : (∫ x in (0:ℝ)..1, x^r*x^i) =
      ((1/((r:ℚ)+i+1):ℚ):ℝ) := by
    simp only [← pow_add,integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    push_cast
    ring
  simpa only [div_eq_mul_inv,one_mul] using linear_moments (fun x : ℝ => x^r)
    (by fun_prop) _ hm (List.range (j+1)) (legA j)

theorem continuous_legFun (j : ℕ) : Continuous (legFun j) :=
  polyFun_cont (legA j) _

private theorem leg_orthogonal_below (i j : ℕ) (hi : i < 23) (hij : j ≤ i) :
    (∫ x in (0:ℝ)..1, legFun i x*legFun j x) =
      (if i=j then 1/(2*(i:ℝ)+1) else 0) := by
  have hh (t : ℕ) : (∫ x in (0:ℝ)..1, legFun i x*x^t)=(monLeg i t : ℝ) := by
    simpa only [mul_comm] using mono_leg i t
  calc
    _ = (legLeg i j : ℝ) := linear_moments _ (continuous_legFun i) _ hh _ (legA j)
    _ = _ := by rw [lowGramBelow i j hi hij]; split_ifs <;> push_cast <;> ring

theorem leg_orthogonal (i j : ℕ) (hi : i < 23) (hj : j < 23) :
    (∫ x in (0:ℝ)..1, legFun i x*legFun j x) =
      (if i=j then 1/(2*(i:ℝ)+1) else 0) := by
  by_cases h : j ≤ i
  · exact leg_orthogonal_below i j hi h
  · have hji : j ≠ i := by omega
    have hh := leg_orthogonal_below j i hj (by omega)
    rw [if_neg hji] at hh
    rw [if_neg hji.symm]
    simpa only [mul_comm] using hh

end FortyBoxSpline
end
