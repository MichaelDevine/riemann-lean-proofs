/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
The physical L² Gram after removing the low Legendre directions.
-/
import ClippedLegendre
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace FortyBoxSpline
open M40Clipped

def pairing (f g : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, f x*g x
def spike (k p : ℕ) (x : ℝ) : ℝ := (max ((endpoint k:ℝ)-x) 0)^(p+1)
def coeffL (k p j : ℕ) : ℝ := (2*(j:ℝ)+1)*(legCoefficient k (p+1) j : ℝ)
def low (k p : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 23, coeffL k p j * legFun j x
def remnant (k p : ℕ) (x : ℝ) : ℝ := spike k p x - low k p x

private theorem spike_cont (k p : ℕ) : Continuous (spike k p) := by unfold spike; fun_prop
private theorem low_cont (k p : ℕ) : Continuous (low k p) := by
  unfold low
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_legFun j)

theorem pairing_symm (f g : ℝ → ℝ) : pairing f g = pairing g f := by
  unfold pairing
  apply intervalIntegral.integral_congr
  intro x _
  ring

private theorem pairing_sub (f h g : ℝ → ℝ) (hf : Continuous f) (hh : Continuous h)
    (hg : Continuous g) :
    pairing (fun x => f x - h x) g = pairing f g - pairing h g := by
  unfold pairing
  simp only [sub_mul]
  have A : Continuous (fun x => f x*g x) := by fun_prop
  have B : Continuous (fun x => h x*g x) := by fun_prop
  exact intervalIntegral.integral_sub (A.intervalIntegrable 0 1) (B.intervalIntegrable 0 1)

private theorem pairing_low (k p : ℕ) (g : ℝ → ℝ) (hg : Continuous g) :
    pairing (low k p) g =
      ∑ j ∈ Finset.range 23, coeffL k p j * pairing (legFun j) g := by
  unfold pairing low
  simp only [Finset.sum_mul,mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · intro i _
    have hi := continuous_legFun i
    exact (show Continuous (fun x => coeffL k p i*(legFun i x*g x)) by fun_prop).intervalIntegrable 0 1

theorem remnant_orthogonal (k p j : ℕ) (hk : k≤20) (hj : j<23) :
    pairing (remnant k p) (legFun j) = 0 := by
  unfold remnant
  rw [pairing_sub _ _ _ (spike_cont k p) (low_cont k p) (continuous_legFun j),pairing_low _ _ _ (continuous_legFun j)]
  change (∫ x in (0:ℝ)..1, (max ((endpoint k:ℝ)-x) 0)^(p+1)*legFun j x) - _ = _
  rw [clipped_leg _ _ _ hk, Finset.sum_eq_single j]
  · rw [show pairing (legFun j) (legFun j) = 1/(2*(j:ℝ)+1) by
          simpa [pairing] using leg_orthogonal j j hj hj]
    unfold coeffL
    field_simp <;> ring
  · intro i hi hij
    have h := leg_orthogonal i j (Finset.mem_range.mp hi) hj
    simp [pairing,h,hij]
  · exact fun hj' => (hj' (Finset.mem_range.mpr hj)).elim

private theorem sum_range_list {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

/-- Exact physical Gram, including all off-diagonal entries and both knot orders. -/
theorem complement_spec (k l p q : ℕ) (hk : k≤20) (hl : l≤20)
    (hp : p+1≤5) (hq : q+1≤5) :
    pairing (remnant k p) (remnant l q) = (complement (k,p+1) (l,q+1) : ℝ) := by
  have hrc : Continuous (remnant k p) := (spike_cont k p).sub (low_cont k p)
  have Hlow : pairing (low l q) (remnant k p)=0 := by
    rw [pairing_low _ _ _ hrc]
    apply Finset.sum_eq_zero
    intro j hj
    rw [pairing_symm,remnant_orthogonal _ _ _ hk (Finset.mem_range.mp hj), mul_zero]
  have hraw : pairing (spike k p) (spike l q) =
      ((if k≤l then orderedProduct k (p+1) l (q+1) else orderedProduct l (q+1) k (p+1)):ℚ) := by
    by_cases h : k≤l
    · rw [if_pos h]; exact raw_pair _ _ _ _ h hk hp hq
    · rw [if_neg h,pairing_symm]; exact raw_pair _ _ _ _ (by omega) hl hq hp
  rw [pairing_symm, show remnant l q = (fun x => spike l q x - low l q x) by rfl,
      pairing_sub _ _ _ (spike_cont l q) (low_cont l q) hrc,Hlow,sub_zero,pairing_symm,
      show remnant k p = (fun x => spike k p x - low k p x) by rfl,
      pairing_sub _ _ _ (spike_cont k p) (low_cont k p) (spike_cont l q), hraw,
      pairing_low _ _ _ (spike_cont l q)]
  unfold complement
  simp only [sum_range_list]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [pairing_symm, show pairing (spike l q) (legFun j) = (legCoefficient l (q+1) j : ℝ)
      from clipped_leg l q j hl]
  unfold coeffL
  ring

end FortyBoxSpline
end
