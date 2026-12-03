/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import MarkedBoundedPhysical

open scoped BigOperators
noncomputable section
namespace FortyBoxGram

private theorem prime_mark_le_linear {X L : ℝ} (hx : 1 ≤ X)
    (hL : 0 < L) (hXL : Real.log X ≤ L) (r : ℕ) {p : ℕ}
    (hp : p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime) :
    (Real.log p / L)^(r+1) ≤ Real.log p / L := by
  have hm := Finset.mem_filter.mp hp
  have hpx : (p : ℝ) ≤ X :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hm.1).2).trans (Nat.floor_le (by linarith))
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hm.2.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hm.2.one_le
  have hq : 0 ≤ Real.log p / L := div_nonneg (Real.log_nonneg hp1) hL.le
  have hq' : Real.log p / L ≤ 1 :=
    (div_le_one hL).mpr ((Real.log_le_log hp0 hpx).trans hXL)
  rw [pow_succ]
  simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq' (n := r)) hq

/-- An unrestricted fresh marked prime has uniformly bounded harmonic mass. -/
theorem prime_mark_mass :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X L : ℝ}, 1 ≤ X → 0 < L → Real.log X ≤ L → ∀ r : ℕ,
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (Real.log p/L)^(r+1)/(p:ℝ)
        ≤ (Real.log X+C)/L := by
  obtain ⟨C,hC,h⟩ := BHB.MTP.sum_prime_log_div_le
  refine ⟨C,hC,?_⟩
  intro X L hX hL hXL r
  calc _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (Real.log p/(p:ℝ))/L := by
          refine Finset.sum_le_sum fun p hp => ?_
          have e : Real.log p/(p:ℝ)/L = Real.log p/L/(p:ℝ) := by ring
          rw [e]
          exact div_le_div_of_nonneg_right (prime_mark_le_linear hX hL hXL r hp)
            (Nat.cast_nonneg p)
       _ ≤ _ := by
          rw [← Finset.sum_div]
          exact div_le_div_of_nonneg_right (h X hX) hL.le

/-- A fresh prime in the boundary term of the uniform RH LLsum estimate
costs one inverse log, even when its allowed interval ends at X = y/d. -/
theorem prime_mark_boundary {δ X L : ℝ} (hδ : 0 < δ) (hX : 1 ≤ X)
    (hL : 0 < L) (hXL : Real.log X ≤ L) (r : ℕ) :
    ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (Real.log p/L)^(r+1)/(p:ℝ) * ((p:ℝ)/X)^δ
      ≤ (1/δ + 2*(Real.log 4+4))/L := by
  have hX0 : 0 < X := by linarith
  have hpow : 0 < X^δ := Real.rpow_pos_of_pos hX0 _
  calc _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
            (Real.log p * (p:ℝ)^(δ-1))/(L * X^δ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp0 : (0:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
          have he : (Real.log p/L)/(p:ℝ) * ((p:ℝ)/X)^δ =
              (Real.log p * (p:ℝ)^(δ-1))/(L * X^δ) := by
            rw [Real.div_rpow hp0.le hX0.le, Real.rpow_sub_one hp0.ne']
            field_simp
            <;> ring
          rw [← he]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (prime_mark_le_linear hX hL hXL r hp) hp0.le)
            (Real.rpow_nonneg (div_nonneg hp0.le hX0.le) _)
       _ ≤ _ := by
          rw [← Finset.sum_div, div_le_iff₀ (mul_pos hL hpow)]
          have he : (1/δ + 2*(Real.log 4+4))/L * (L * X^δ) =
              (1/δ + 2*(Real.log 4+4))*X^δ := by field_simp
          rw [he]
          exact BHB.MTP.AQ.sum_prime_log_rpow_le hδ hX

end FortyBoxGram
end
