/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramOuterDivisors

open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram
open BHB.MT.SQ

/-- All physical labels have exponent at least two. Each extra independent
incidence of its prime supplies two inverse logarithms in the collision sum. -/
theorem prime_double_denominator :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X L : ℝ}, 1 ≤ X → 0 < L → Real.log X ≤ L → ∀ r : ℕ,
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (Real.log p/L)^(r+2)/((p:ℝ)*(p-1))) ≤ C/L^2 := by
  obtain ⟨C,hC,h⟩ := BHB.MTP.sum_prime_log_sq_div_le
  refine ⟨C,hC,?_⟩
  intro X L hX hL hXL r
  calc _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
             (Real.log p ^ 2 / ((p:ℝ)*(p-1)))/L^2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hm := Finset.mem_filter.mp hp
          have h1 : (1:ℝ) ≤ p := by exact_mod_cast hm.2.one_le
          have h0 : (0:ℝ) < p := by linarith
          have hpx := (Nat.cast_le.mpr (Finset.mem_Icc.mp hm.1).2).trans
            (Nat.floor_le (by linarith : 0 ≤ X))
          have hq := div_nonneg (Real.log_nonneg h1) hL.le
          have hq' := (div_le_one hL).mpr ((Real.log_le_log h0 hpx).trans hXL)
          have he : (Real.log p/L)^(r+2) ≤ (Real.log p/L)^2 := by
            rw [pow_add]
            simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq' (n := r))
              (sq_nonneg (Real.log p/L))
          calc _ ≤ (Real.log p/L)^2/((p:ℝ)*(p-1)) :=
                   div_le_div_of_nonneg_right he (mul_nonneg h0.le (sub_nonneg.mpr h1))
               _ = _ := by rw [div_pow]; ring
       _ ≤ _ := by
         rw [← Finset.sum_div]
         exact div_le_div_of_nonneg_right (h _) (sq_nonneg L)

theorem outer_free_collision :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ (N : ℕ) (X L : ℝ), 1 ≤ N → 1 ≤ X →
      0 < L → Real.log X ≤ L → ∀ r : ℕ,
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (Real.log p/L)^(r+2)/(p:ℝ) *
           (∑ n ∈ Finset.Icc 1 N, if p ∣ n then cw n else 0)) ≤
        (A+Real.log N) * (C/L^2) := by
  obtain ⟨A,hA,ha⟩ := outer_divisibility_cost
  obtain ⟨C,hC,hc⟩ := prime_double_denominator
  refine ⟨A,C,hA,hC,?_⟩
  intro N X L hN hX hL hXL r
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hK : 0 ≤ A + Real.log N := add_nonneg hA (Real.log_nonneg hN')
  calc _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
              (A + Real.log N) * ((Real.log p/L)^(r+2)/((p:ℝ)*(p-1))) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hprime := (Finset.mem_filter.mp hp).2
          have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hprime.one_le
          have hq := div_nonneg (Real.log_nonneg hp1) hL.le
          have h := mul_le_mul_of_nonneg_left (ha N p hprime)
            (div_nonneg (pow_nonneg hq (r+2)) (Nat.cast_nonneg p))
          refine h.trans_eq ?_
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
       _ ≤ _ := by
         rw [← Finset.mul_sum]
         exact mul_le_mul_of_nonneg_left (hc hX hL hXL r) hK

end FortyBoxGram
end
