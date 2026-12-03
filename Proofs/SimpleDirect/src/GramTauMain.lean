/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import MarkedBoundedPhysical

open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram
open BHB.MTP

/-- Total error replacing the right free-prime multiplier by its explicit
five-exponential leading function, uniformly on BHB's Cauchy shift polydisc. -/
theorem sum_tau_replacement :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {X L ρ : ℝ}, 1 ≤ X → 0 < L → Real.log X ≤ L →
      0 < ρ → ρ*Real.log X ≤ 1/100 → ∀ (r : ℕ) (e α ν β w : ℂ),
      ‖e‖ ≤ 6*ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
        (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
          (Real.log p/L)^(r+1)/((p:ℝ)-1) *
            ‖(1-taup e α ν β w p)-msh e α ν β w (Real.log p)‖) ≤ K*(ρ/L) := by
  obtain ⟨A,ha⟩ := norm_delta_sub_msh_le
  obtain ⟨C,hC,hc⟩ := sum_prime_log_sq_div_le
  refine ⟨|A| * C, mul_nonneg (abs_nonneg _) hC, ?_⟩
  intro X L ρ hX hL hXL hρ hρx r e α ν β w he hα hν hβ hw
  let S := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  have hfac : 0 ≤ |A| * ρ/L := div_nonneg (mul_nonneg (abs_nonneg _) hρ.le) hL.le
  have hpwise (p : ℕ) (hp : p ∈ S) :
      (Real.log p/L)^(r+1)/((p:ℝ)-1) * ‖(1-taup e α ν β w p)-msh e α ν β w (Real.log p)‖ ≤
        (|A| * ρ/L) * (Real.log p^2/((p:ℝ)*(p-1))) := by
    obtain ⟨hm,hp'⟩ := Finset.mem_filter.mp hp
    have hp1 : (1:ℝ)<p := by exact_mod_cast hp'.one_lt
    have hp0 : (0:ℝ)<p := by linarith
    have hpp : (p:ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans
      (Nat.floor_le (by linarith))
    have hlog := Real.log_le_log hp0 hpp
    have hlog0 := Real.log_natCast_nonneg p
    have hq := div_nonneg hlog0 hL.le
    have hq' := (div_le_one hL).mpr (hlog.trans hXL)
    have hq1 : (Real.log p/L)^(r+1) ≤ Real.log p/L := by
      rw [pow_succ]
      simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hq hq' (n := r)) hq
    have ha' := ha ρ p hp' hρ ((mul_le_mul_of_nonneg_left hlog hρ.le).trans hρx)
      e α ν β w he hα hν hβ hw
    have hnorm : ‖(1-taup e α ν β w p)-msh e α ν β w (Real.log p)‖ ≤
        |A| * ρ*Real.log p/p :=
      ha'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self A) hρ.le) hlog0) hp0.le)
    calc _ ≤ (Real.log p/L)/((p:ℝ)-1) * (|A| * ρ*Real.log p/p) :=
              mul_le_mul (div_le_div_of_nonneg_right hq1 (sub_nonneg.mpr hp1.le)) hnorm
                (norm_nonneg _) (div_nonneg hq (sub_nonneg.mpr hp1.le))
         _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  calc _ ≤ ∑ p ∈ S, (|A| * ρ/L) * (Real.log p^2/((p:ℝ)*(p-1))) :=
             Finset.sum_le_sum hpwise
       _ ≤ (|A| * ρ/L)*C := by
             rw [← Finset.mul_sum]
             exact mul_le_mul_of_nonneg_left (hc _) hfac
       _ = _ := by ring

/-- These are the five pulses on the right.  The actual multiplier is
1-msh, whereas its signed contribution to a forced fresh prime is msh-1. -/
theorem signed_tau_pulses (e α ν β w : ℂ) (x : ℝ) :
    msh e α ν β w x - 1 =
      Complex.exp ((e+w)*(x:ℂ)) - Complex.exp (w*(x:ℂ)) +
      Complex.exp ((w-ν)*(x:ℂ)) - Complex.exp ((w-ν-β)*(x:ℂ)) -
      Complex.exp ((w-α)*(x:ℂ)) := by
  unfold msh
  ring
end FortyBoxGram
end
