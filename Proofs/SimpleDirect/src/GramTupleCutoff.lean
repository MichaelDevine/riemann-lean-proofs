/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramIncidencePartition

open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram

def endpoint (y : ℝ) (K : ℕ) : ℝ := Real.log (y/K)

private theorem cut_iff_exp (y : ℝ) (hy : 0 < y) (K m : ℕ) (hK : 0 < K) :
    m ≤ ⌊Real.exp (endpoint y K)⌋₊ ↔ m*K ≤ ⌊y⌋₊ := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  rw [endpoint,Real.exp_log (div_pos hy hk),Nat.floor_div_natCast,Nat.le_div_iff_mul_le hK]

theorem two_cut_iff (y : ℝ) (hy : 0 < y) (D X Y m : ℕ) (hD : 0 < D) (hX : 0 < X) (hY : 0 < Y) :
    m ≤ ⌊Real.exp (min (endpoint y (D*X)) (endpoint y (D*Y)))⌋₊ ↔
      (D*m)*X ≤ ⌊y⌋₊ ∧ (D*m)*Y ≤ ⌊y⌋₊ := by
  have f (a b : ℝ) : Real.exp (min a b) = min (Real.exp a) (Real.exp b) := by
    rcases le_total a b with h|h
    · simp [min_eq_left h,min_eq_left (Real.exp_le_exp.mpr h)]
    · simp [min_eq_right h,min_eq_right (Real.exp_le_exp.mpr h)]
  rw [f]
  have ff (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      m ≤ ⌊min a b⌋₊ ↔ m ≤ ⌊a⌋₊ ∧ m ≤ ⌊b⌋₊ := by
    rw [Nat.le_floor_iff (le_min ha hb),le_min_iff,Nat.le_floor_iff ha,Nat.le_floor_iff hb]
  rw [ff _ _ (Real.exp_pos _).le (Real.exp_pos _).le,
    cut_iff_exp y hy _ m (Nat.mul_pos hD hX),cut_iff_exp y hy _ m (Nat.mul_pos hD hY)]
  simp only [Nat.mul_left_comm,Nat.mul_assoc]

theorem residual_log (y : ℝ) (hy : 0 < y) {D X m : ℕ} (hD : 0 < D) (hX : 0 < X) (hm : 0 < m) :
    Real.log (y/((D*m*X:ℕ):ℝ)) = endpoint y (D*X)-Real.log m := by
  have hd : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hx : (X:ℝ) ≠ 0 := by exact_mod_cast hX.ne'
  have hmm : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [Nat.cast_mul,endpoint,Real.log_div hy.ne' (mul_ne_zero (mul_ne_zero hd hmm) hx),
    Real.log_div hy.ne' (mul_ne_zero hd hx),Real.log_mul hd hx,
    Real.log_mul (mul_ne_zero hd hmm) hx,Real.log_mul hd hmm]
  ring

open Classical in
/-- Collect both native floor cutoffs, even below the threshold where the
residual range is empty, and move both profiles to the common log variable. -/
theorem residual_two_cuts (y : ℝ) (hy : 0 < y) (D X Y : ℕ)
    (hD : 0 < D) (hX : 0 < X) (hY : 0 < Y) (A Q : ℝ → ℂ) (c : ℕ → ℂ) :
    (∑ m ∈ Finset.Icc 1 (⌊y⌋₊/D), c m*
      ((if D*m*X ≤ ⌊y⌋₊ then A (Real.log (y/((D*m*X:ℕ):ℝ))) else 0)*
       (if D*m*Y ≤ ⌊y⌋₊ then Q (Real.log (y/((D*m*Y:ℕ):ℝ))) else 0))) =
    ∑ m ∈ Finset.Icc 1 ⌊Real.exp (min (endpoint y (D*X)) (endpoint y (D*Y)))⌋₊,
      c m*(A (endpoint y (D*X)-Real.log m)*Q (endpoint y (D*Y)-Real.log m)) := by
  let I := Finset.Icc 1 (⌊y⌋₊/D)
  let V := min (endpoint y (D*X)) (endpoint y (D*Y))
  let good := fun m : ℕ => m ≤ ⌊Real.exp V⌋₊
  have hset : I.filter good = Finset.Icc 1 ⌊Real.exp V⌋₊ := by
    ext m
    change (m ∈ (Finset.Icc 1 (⌊y⌋₊/D)).filter good) ↔ _
    rw [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hm,_⟩,hk⟩; exact ⟨hm,hk⟩
    · rintro ⟨hm,hk⟩
      obtain ⟨ha,_⟩ := (two_cut_iff y hy D X Y m hD hX hY).mp hk
      have hmD : m*D ≤ ⌊y⌋₊ := by
        rw [Nat.mul_comm m D]
        exact (Nat.le_mul_of_pos_right (D*m) hX).trans ha
      exact ⟨⟨hm,(Nat.le_div_iff_mul_le hD).mpr hmD⟩,hk⟩
  rw [←hset,Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 := (Finset.mem_Icc.mp hm).1
  have hg := two_cut_iff y hy D X Y m hD hX hY
  by_cases h : good m
  · rcases hg.mp h with ⟨ha,hq⟩
    simp only [if_pos ha,if_pos hq,if_pos (show m ≤ ⌊Real.exp V⌋₊ from h),residual_log y hy hD hX hm1,residual_log y hy hD hY hm1]
  · have hf : ¬(D*m*X ≤ ⌊y⌋₊ ∧ D*m*Y ≤ ⌊y⌋₊) := fun t => h (hg.mpr t)
    rw [if_neg h]
    by_cases hx : D*m*X ≤ ⌊y⌋₊
    · simp [hx,show ¬D*m*Y ≤ ⌊y⌋₊ from fun hq => hf ⟨hx,hq⟩]
    · simp [hx]

end FortyBoxGram
end
