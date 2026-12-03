/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramOuterDivisors

open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram
open BHB.MTP BHB.MT.SQ

/-- On m≤y, the entire Euler weight in the residual divisor sum is
bounded independently of all marked primes, heights and Cauchy shifts. -/
theorem uniform_tfac_product :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {l ρ : ℝ}, 0 < ρ → ρ*l ≤ 1/100 →
    ∀ (e α ν β : ℂ), ‖e‖ ≤ 6*ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ∀ (m : ℕ), 0 < m → Real.log m ≤ l →
      ‖∏ p ∈ m.primeFactors, tfac e α ν β p‖ ≤ K := by
  obtain ⟨C,hC⟩ := norm_tfac_sub_one_le
  refine ⟨Real.exp (|C|/100), (Real.exp_pos _).le, ?_⟩
  intro l ρ hρ hρl e α ν β he hα hν hβ m hm hml
  have hsum : (∑ p ∈ m.primeFactors, Real.log p) ≤ Real.log m := by
    simpa only [FortyBoxMarked.xp,div_one] using
      (FortyBoxMarked.sum_xp_le (L:=1) (by norm_num) hm)
  have hprod (p : ℕ) (hp : p ∈ m.primeFactors) :
      ‖tfac e α ν β p‖ ≤ Real.exp (|C| * ρ * Real.log p) := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hprime.one_le
    have hp0 : (0:ℝ) < p := by linarith
    have hlp : Real.log p ≤ l := (Real.log_le_log hp0 (by exact_mod_cast
      (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)))).trans hml
    have h := hC ρ p hprime hρ ((mul_le_mul_of_nonneg_left hlp hρ.le).trans hρl)
      e α ν β he hα hν hβ
    have hlog := Real.log_natCast_nonneg p
    have hadd := norm_add_le (tfac e α ν β p - 1) 1
    rw [sub_add_cancel,norm_one] at hadd
    have h' : C*ρ*Real.log p/p ≤ |C| * ρ * Real.log p :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C) hρ.le) hlog) hp0.le).trans
        (div_le_self (by positivity) hp1)
    exact hadd.trans ((add_le_add (h.trans h') (le_refl 1)).trans (Real.add_one_le_exp _))
  calc _ = ∏ p ∈ m.primeFactors, ‖tfac e α ν β p‖ := norm_prod _ _
       _ ≤ ∏ p ∈ m.primeFactors, Real.exp (|C| * ρ * Real.log p) :=
             Finset.prod_le_prod (fun _ _ => norm_nonneg _) hprod
       _ ≤ _ := by
             rw [← Real.exp_sum, ← Finset.mul_sum]
             apply Real.exp_le_exp.mpr
             calc _ ≤ |C| * (ρ * l) := by
                         rw [← mul_assoc]
                         exact mul_le_mul_of_nonneg_left (hsum.trans hml) (by positivity)
                  _ ≤ |C| / 100 := by
                         simpa only [one_div,div_eq_mul_inv,one_mul] using
                           mul_le_mul_of_nonneg_left hρl (abs_nonneg C)

/-- Uniform union bound for all forbidden prime incidences, allowing
complex test integrands and arbitrarily many primes in the mask. -/
theorem outer_mask_cost :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (B : Finset ℕ), (∀ p ∈ B, p.Prime) →
      ∀ G : ℕ → ℂ, ∀ K : ℝ, 0 ≤ K → (∀ n ∈ Finset.Icc 1 N, ‖G n‖ ≤ K) →
      ‖∑ n ∈ Finset.Icc 1 N,
          if ∃ p ∈ B, p ∣ n then ((cw n : ℝ):ℂ)*G n else 0‖ ≤
         K*(C+Real.log N)*∑ p ∈ B, 1/((p:ℝ)-1) := by
  obtain ⟨C,hC,h⟩ := outer_divisibility_cost
  refine ⟨C,hC,?_⟩
  intro N B hB G K hK hG
  classical
  have hpoint (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      ‖if ∃ p ∈ B, p ∣ n then ((cw n:ℝ):ℂ)*G n else 0‖ ≤
        K*∑ p ∈ B, if p ∣ n then cw n else 0 := by
    have hpos (p : ℕ) (hp : p ∈ B) : 0 ≤ (if p ∣ n then cw n else 0) := by
      split_ifs <;> first | exact cw_nonneg n | rfl
    by_cases e : ∃ p ∈ B, p ∣ n
    · rw [if_pos e,norm_mul,Complex.norm_real,Real.norm_of_nonneg (cw_nonneg n),mul_comm]
      obtain ⟨p,hp,hpn⟩ := e
      have hs := Finset.single_le_sum hpos hp
      rw [if_pos hpn] at hs
      exact mul_le_mul (hG n hn) hs (cw_nonneg n) hK
    · rw [if_neg e,norm_zero]
      exact mul_nonneg hK (Finset.sum_nonneg hpos)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpoint).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  calc _ ≤ K*∑ p ∈ B, (C+Real.log N)/((p:ℝ)-1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p hp => h N p (hB p hp))) hK
       _ = _ := by simp only [Finset.mul_sum,div_eq_mul_inv,one_mul]; apply Finset.sum_congr rfl; intros; ring
end FortyBoxGram
end
