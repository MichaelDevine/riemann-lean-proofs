/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPrimeLocalLimit

open scoped BigOperators Nat Real
open BHB.MTP
noncomputable section
namespace FortyBoxGram

theorem physical_local_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ : ℝ} {p : ℕ}, 0 < ρ → p.Prime → ρ*Real.log p ≤ 1/100 →
      ∀ (e α ν β w : ℂ), ‖e‖ ≤ 6*ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
      ∀ k : PrimeRole, let u := 1/((p:ℝ)-1)
      let a := -((p:ℂ)^(-(e+w)))
      let q := -taup e α ν β w p
      let q₀ := msh e α ν β w (Real.log p)-1
      ‖localExact u (tfac e α ν β p) a q k-localLimit a q₀ k‖ ≤ C*u := by
  obtain ⟨T,hT⟩ := norm_tfac_sub_one_le
  obtain ⟨E,hE⟩ := norm_delta_sub_msh_le
  obtain ⟨Z,hZ,hphase⟩ := physical_phase_bound
  let B := 1+Z+|T|+|E|
  have hB : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg T,abs_nonneg E]
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨2*B^2+3*B+1,by positivity,?_⟩
  intro ρ p hρ hp hlog e α ν β w he hα hν hβ hw k
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  let u := 1/((p:ℝ)-1)
  have hu : 0 ≤ u := one_div_nonneg.mpr hp1.le
  have hu1 : u ≤ 1 := (div_le_one hp1).mpr (by linarith)
  have hz : Z ≤ B := by dsimp [B]; linarith [abs_nonneg T,abs_nonneg E]
  have aux {A : ℝ} (hA : |A| ≤ B) :
      A*ρ*Real.log p/p ≤ B*u := by
    have hl : 0 ≤ ρ*Real.log p := mul_nonneg hρ.le (Real.log_natCast_nonneg p)
    have hc : A*(ρ*Real.log p) ≤ B := by
      calc _ ≤ |A| *(ρ*Real.log p) := mul_le_mul_of_nonneg_right (le_abs_self A) hl
           _ ≤ |A| *1 := mul_le_mul_of_nonneg_left (hlog.trans (by norm_num : (1:ℝ)/100 ≤ 1)) (abs_nonneg A)
           _ ≤ B := by simpa only [mul_one] using hA
    calc _ ≤ B/(p:ℝ) := div_le_div_of_nonneg_right (by simpa only [mul_assoc] using hc) hp0.le
         _ ≤ B/((p:ℝ)-1) := div_le_div_of_nonneg_left hB0 hp1 (by linarith)
         _ = B*u := by dsimp only [u]; ring
  have hpbox : p ∈ freshPrimes (p:ℝ) 1 := by
    simp only [freshPrimes,Nat.cast_one,div_one,Nat.floor_natCast,Finset.mem_filter,Finset.mem_Icc]
    exact ⟨⟨⟨hp.one_le,le_refl _⟩,hp⟩,fun hd => hp.ne_one (Nat.eq_one_of_dvd_one hd)⟩
  have ph := hphase hρ hlog e α ν β w he hα hν hβ hw 1 p (by norm_num)
    (by simpa using (show (1:ℝ) ≤ p by linarith)) hpbox
  rw [phaseCoeff_A hp,phaseCoeff_Q hp] at ph
  have ht := (hT ρ p hp hρ hlog e α ν β he hα hν hβ).trans
    (aux (by dsimp [B]; linarith [abs_nonneg E]))
  have hq := (hE ρ p hp hρ hlog e α ν β w he hα hν hβ hw).trans
    (aux (by dsimp [B]; linarith [abs_nonneg T]))
  have hdiff : -taup e α ν β w p-(msh e α ν β w (Real.log p)-1) =
      (1-taup e α ν β w p)-msh e α ν β w (Real.log p) := by ring
  dsimp only
  apply localFactor_error hu hu1 hB ht (ph.1.trans hz) (ph.2.trans hz) _ k
  rw [hdiff]
  exact hq

end FortyBoxGram
end
