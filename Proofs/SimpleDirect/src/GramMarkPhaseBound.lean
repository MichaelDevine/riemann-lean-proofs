/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramHeightMarkTransfer

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open Complex BHB.MTP
noncomputable section
namespace FortyBoxGram

theorem phaseCoeff_A {p : ℕ} (hp : p.Prime) (s : ℂ) :
    phaseCoeff (aWeight s) p = -(p:ℂ)^(-s) := by
  have hc : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hm : (μ p:ℂ) = -1 := by rw [ArithmeticFunction.moebius_apply_prime hp]; norm_num
  rw [phaseCoeff,aWeight,hm,show (-1-s:ℂ) = -1 + -s by ring,
    Complex.cpow_add _ _ hc,Complex.cpow_neg_one]
  field_simp [hc]

theorem phaseCoeff_Q {p : ℕ} (hp : p.Prime) (τ : ℕ → ℂ) :
    phaseCoeff (qWeight τ) p = -τ p := by
  have hm : (μ p:ℂ) = -1 := by rw [ArithmeticFunction.moebius_apply_prime hp]; norm_num
  rw [phaseCoeff,qWeight,hm,hp.primeFactors]
  simp only [Finset.prod_singleton]
  field_simp [Nat.cast_ne_zero.mpr hp.ne_zero]

/-- One common constant bounds the two physical fresh-prime coefficients
on the entire closed Cauchy polydisc. -/
theorem physical_phase_bound :
    ∃ B : ℝ, 0≤B ∧ ∀ {y ρ : ℝ}, 0 < ρ → ρ*Real.log y≤1/100 →
      ∀ (e α ν β w : ℂ), ‖e‖≤6*ρ → ‖α‖≤ρ → ‖ν‖≤ρ → ‖β‖≤ρ → ‖w‖≤ρ →
      ∀ n p : ℕ, 0 < n → (n:ℝ)≤y → p ∈ freshPrimes y n →
        ‖phaseCoeff (aWeight (e+w)) p‖≤B ∧
        ‖phaseCoeff (qWeight (taup e α ν β w)) p‖≤B := by
  obtain ⟨C,hC⟩ := norm_delta_le
  refine ⟨2+|C|,by positivity,?_⟩
  intro y ρ hρ hc e α ν β w he hα hν hβ hw n p hn hn' hp
  obtain ⟨_,hny⟩ := reached_modulus hn hn' hp
  have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hp' : (p:ℝ) ≤ y := (Nat.cast_le.mpr (Nat.le_mul_of_pos_left p hn)).trans hny
  have hl' : ρ*Real.log p ≤ 1/100 :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hpr.pos) hp') hρ.le).trans hc
  have hnorm : ‖e+w‖ ≤ 7*ρ := (norm_add_le _ _).trans (by linarith)
  have hprod : ‖e+w‖*Real.log p ≤ 7/100 := by
    calc _ ≤ (7*ρ)*Real.log p := mul_le_mul_of_nonneg_right hnorm hl
         _ ≤ _ := by linarith only [hl']
  rw [phaseCoeff_A hpr,phaseCoeff_Q hpr,norm_neg,norm_neg]
  have ha := LO.norm_cpow_neg_sub_one_le hpr (le_trans hprod (by norm_num))
  have hq := hC ρ p hpr hρ hl' e α ν β w he hα hν hβ hw
  have hx (z : ℂ) : ‖z‖ ≤ 1+‖z-1‖ := by
    have h := norm_add_le (z-1) 1
    rw [sub_add_cancel,norm_one,add_comm] at h
    exact h
  constructor
  · linarith [hx ((p:ℂ)^(-(e+w))),abs_nonneg C]
  · have hC' : C*ρ*Real.log p ≤ |C|/100 := by
      calc _ ≤ |C| * (ρ*Real.log p) := by
              rw [←mul_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (le_abs_self C) hρ.le) hl
           _ ≤ _ := (mul_le_mul_of_nonneg_left hl' (abs_nonneg C)).trans_eq (by ring)
    rw [norm_sub_rev] at hq
    linarith [hx (taup e α ν β w p),abs_nonneg C]

end FortyBoxGram
end
