/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
The endpoint columns and the exact residual word contraction.
-/
import ClippedGridExpansion
import ClippedLowAnnihilator

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace FortyBoxSpline
open M40Clipped M40Ordinary

private theorem pairing_sum {α : Type*} (s : Finset α) (a : α → ℝ)
    (f : ℝ → ℝ) (hf : Continuous f) (g : α → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) :
    pairing f (fun x => ∑ i ∈ s, a i*g i x) = ∑ i ∈ s, a i*pairing f (g i) := by
  unfold pairing
  simp_rw [Finset.mul_sum]
  have eq (i : α) (x : ℝ) : f x * (a i*g i x) = a i*(f x*g i x) := by ring
  simp_rw [eq]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · intro i _
    have hgi := hg i
    exact (show Continuous (fun x => a i*(f x*g i x)) by fun_prop).intervalIntegrable 0 1

private theorem low_killed (d p k q : ℕ) (hd : d≤20) :
    pairing (remnant d p) (low k q) = 0 := by
  unfold low
  rw [pairing_sum _ _ _ (cont_remnant d p) _ continuous_legFun]
  apply Finset.sum_eq_zero
  intro i hi
  rw [remnant_orthogonal _ _ _ hd (Finset.mem_range.mp hi),mul_zero]

private theorem reflected_power_killed (d q p : ℕ) (hd : d≤20) (hp : p≤5) :
    pairing (remnant d q) (fun x => (1-x)^p) = 0 := by
  have expand (x : ℝ) : (1-x)^p = ∑ i ∈ Finset.range (p+1),
      ((-1:ℝ)^i*(p.choose i:ℝ))*x^i := by
    rw [show (1:ℝ)-x = -x+1 by ring,add_pow]
    apply Finset.sum_congr rfl
    intro i _
    simp only [one_pow,mul_one,show -x = (-1:ℝ)*x by ring,mul_pow]
    ring
  simp_rw [expand]
  have hs := pairing_sum (Finset.range (p+1)) (fun i => (-1:ℝ)^i*(p.choose i:ℝ))
    (remnant d q) (cont_remnant d q) (fun (i : ℕ) (x : ℝ) => x^i) (fun _ => by fun_prop)
  apply hs.trans
  apply Finset.sum_eq_zero
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [remnant_monomial_zero _ _ hd i (by omega),mul_zero]

def rawPow (k p : ℕ) (x : ℝ) : ℝ := (max ((endpoint k:ℝ)-x) 0)^p
def tabInput (d : Direction) : KnotFunctional := fun k p =>
  if innerGrid k p then complement d (k,p) else 0

/-- Every input to the real functional on the full grid, before sparse
interior extraction. The exponent p here is the actual exponent. -/
theorem residual_input (d q k p : ℕ) (hd : d≤20) (hq : q+1≤5)
    (hk : k≤20) (hp : p≤5) :
    pairing (remnant d q) (rawPow k p) = (tabInput (d,q+1) k p : ℝ) := by
  by_cases h : innerGrid k p
  · have hp' : 0 < p := h.2.2.1
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp')
    have spec := complement_spec d k q p hd hk hq hp
    have killed := low_killed d q k p hd
    change pairing (remnant d q) (spike k p) = _
    have eq : pairing (remnant d q) (remnant k p) =
        pairing (remnant d q) (spike k p)-pairing (remnant d q) (low k p) := by
      unfold pairing remnant
      simp only [mul_sub]
      apply intervalIntegral.integral_sub
      · exact ((cont_remnant d q).mul (show Continuous (spike k p) by unfold spike; fun_prop)).intervalIntegrable ..
      · have hc : Continuous (low k p) := by
          unfold low
          exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_legFun i)
        exact ((cont_remnant d q).mul hc).intervalIntegrable ..
    rw [eq,killed,sub_zero] at spec
    simpa [tabInput,h] using spec
  · simp only [tabInput,if_neg h,Rat.cast_zero]
    by_cases hp0 : p=0
    · subst p
      have hraw : rawPow k 0 = fun x : ℝ => x^0 := by funext x; simp [rawPow]
      rw [hraw]
      exact remnant_monomial_zero d q hd 0 (by decide)
    have edge : k=0 ∨ k=20 := by unfold innerGrid at h; omega
    rcases edge with rfl | rfl
    · unfold pairing
      have eq : (∫ x in (0:ℝ)..1, remnant d q x * rawPow 0 p x) =
          ∫ _x in (0:ℝ)..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le zero_le_one] at hx
        simp [rawPow,endpoint,max_eq_right (neg_nonpos.mpr hx.1),zero_pow hp0]
      rw [eq]
      simp
    · calc
        pairing (remnant d q) (rawPow 20 p) =
            pairing (remnant d q) (fun x => (1-x)^p) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [Set.uIcc_of_le zero_le_one] at hx
          have he : (endpoint 20 : ℝ)=1 := by norm_num [endpoint]
          simp [rawPow,he, max_eq_left (sub_nonneg.mpr hx.2)]
        _ = 0 := reflected_power_killed d q p hd hp

private theorem list_to_set_sum {α : Type*} [DecidableEq α] (xs : List α) (h : xs.Nodup)
    (f : α → ℚ) : ∑ i ∈ xs.toFinset, f i = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hn,hxs⟩ := List.nodup_cons.mp h
    simpa [List.toFinset_cons,hn,ih hxs]

private theorem grid_filter :
    grid.filter (fun d => innerGrid d.1 d.2) = directions.toFinset := by decide +kernel

private theorem directions_nodup : directions.Nodup := by decide +kernel

theorem residual_word (d : Direction) (w : Word) :
    wordResponse (tabInput d) w =
      (directions.map (fun e => complement d e * coeff w e)).sum := by
  rw [word_inner_expansion w (tabInput d) (fun k p hp => by simp [tabInput,hp]),
    ← list_to_set_sum directions directions_nodup, ← grid_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : innerGrid e.1 e.2 <;> simp [tabInput,h]

/-- Exact variational correction used in the native refit. -/
theorem clipped_entry_response (u v : Word) :
    clippedEntry u v = 6*psi*(directions.map (fun d =>
      coeff u d * wordResponse (tabInput d) v)).sum := by
  simp only [residual_word,clippedEntry]

end FortyBoxSpline
end
