/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPhysicalLocalLimit
import GramPulseProductError

open scoped BigOperators Nat Real
open BHB.MTP Distinct67
noncomputable section
namespace FortyBoxGram

def arithmeticFactor (e α ν β w : ℂ) (k : PrimeRole) (p : ℕ) : ℂ :=
  localExact (1/((p:ℝ)-1)) (tfac e α ν β p)
    (-((p:ℂ)^(-(e+w)))) (-taup e α ν β w p) k

def limitingFactor (e α ν β w : ℂ) (k : PrimeRole) (p : ℕ) : ℂ :=
  localLimit (-((p:ℂ)^(-(e+w)))) (msh e α ν β w (Real.log p)-1) k

theorem local_uniform_both :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ ∀ {ρ : ℝ} {p : ℕ}, 0 < ρ → p.Prime → ρ*Real.log p ≤ 1/100 →
      ∀ (e α ν β w : ℂ), ‖e‖ ≤ 6*ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
      ∀ k : PrimeRole, ‖arithmeticFactor e α ν β w k p‖ ≤ B ∧ ‖limitingFactor e α ν β w k p‖ ≤ B ∧
       ‖arithmeticFactor e α ν β w k p-limitingFactor e α ν β w k p‖ ≤ C*(1/((p:ℝ)-1)) := by
  obtain ⟨C,hC,hd⟩ := physical_local_error
  obtain ⟨Z,hZ,hphase⟩ := physical_phase_bound
  refine ⟨1+2*Z+2*C,C,by linarith,hC,?_⟩
  intro ρ p hρ hp hl e α ν β w he hα hν hβ hw
  let u := 1/((p:ℝ)-1)
  let F := fun k => arithmeticFactor e α ν β w k p
  let G := fun k => limitingFactor e α ν β w k p
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have hu : 0 ≤ u := one_div_nonneg.mpr hp1.le
  have hu1 : u ≤ 1 := (div_le_one hp1).mpr (by linarith)
  have herr (k : PrimeRole) : ‖F k-G k‖ ≤ C*u := hd hρ hp hl e α ν β w he hα hν hβ hw k
  have herr' (k : PrimeRole) : ‖F k-G k‖ ≤ C :=
    (herr k).trans ((mul_le_mul_of_nonneg_left hu1 hC).trans_eq (mul_one _))
  have hpbox : p ∈ freshPrimes (p:ℝ) 1 := by
    simp only [freshPrimes,Nat.cast_one,div_one,Nat.floor_natCast,Finset.mem_filter,Finset.mem_Icc]
    exact ⟨⟨⟨hp.one_le,le_refl _⟩,hp⟩,fun hd => hp.ne_one (Nat.eq_one_of_dvd_one hd)⟩
  have ph := hphase hρ hl e α ν β w he hα hν hβ hw 1 p (by norm_num)
    (by simpa using (show (1:ℝ) ≤ p by linarith)) hpbox
  rw [phaseCoeff_A hp,phaseCoeff_Q hp] at ph
  have hplus : ‖1+(u:ℂ)‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [norm_one,Complex.norm_of_nonneg hu]; linarith)
  have hr : ‖F .freeRight‖ ≤ 2*Z := by
    change ‖(-taup e α ν β w p)*(1+(u:ℂ))‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul ph.2 hplus (norm_nonneg _) hZ).trans_eq (mul_comm _ _)
  have tr (a b : ℂ) : ‖a‖ ≤ ‖a-b‖+‖b‖ := by simpa using norm_add_le (a-b) b
  have lim (k : PrimeRole) : ‖G k‖ ≤ 1+2*Z+C := by
    cases k with
    | shared => change ‖(1:ℂ)‖ ≤ _; rw [norm_one]; linarith
    | bothFree => change ‖(0:ℂ)‖ ≤ _; rw [norm_zero]; linarith
    | freeLeft => exact ph.1.trans (by linarith)
    | freeRight =>
      have h := tr (G .freeRight) (F .freeRight)
      rw [norm_sub_rev] at h
      linarith [herr' .freeRight]
  intro k
  exact ⟨(tr (F k) (G k)).trans (by linarith [herr' k,lim k]),
    (lim k).trans (by linarith),herr k⟩

/-- Complete RH-collar perturbation of every fixed matching and mask:
a uniform O((log T)^(-2)) in the marked prime mass, including the
factor for any unwanted free-free collision. -/
theorem physical_pattern_perturbation {d : ℕ} :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {X L ρ : ℝ}, 1 ≤ X → 1 ≤ L → Real.log X ≤ L → 0 < ρ →
    ρ*Real.log X ≤ 1/100 → ∀ (e α ν β w : ℂ), ‖e‖ ≤ 6*ρ → ‖α‖ ≤ ρ →
      ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ → ∀ (r : Fin d → ℕ) (k : Fin d → PrimeRole),
    (∑ p ∈ distinctPrimeTuples d X, (∏ i, (Real.log (p i)/L)^(r i+2)/(p i:ℝ))*
      ‖(∏ i, arithmeticFactor e α ν β w (k i) (p i))-
        (∏ i, limitingFactor e α ν β w (k i) (p i))‖) ≤ K/L^2 := by
  obtain ⟨B,C,hB,hC,h⟩ := local_uniform_both
  obtain ⟨K,hK,hh⟩ := pulse_tuple_error (d:=d)
  have hhpos : 0 ≤ B := zero_le_one.trans hB
  refine ⟨(B^d*C)*K,by positivity,?_⟩
  intro X L ρ hX hL hXL hρ hx e α ν β w he hα hν hβ hw r k
  apply hh hX hL hXL hB hC r
  intro p hp i
  have hh := (WPB.MB.mem_dpt.mp hp).1 i
  have hpx : (p i:ℝ) ≤ X := (Nat.cast_le.mpr hh.1.2).trans (Nat.floor_le (zero_le_one.trans hX))
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hh.2.pos) hpx) hρ.le
  exact h hρ hh.2 (hl.trans hx) e α ν β w he hα hν hβ hw (k i)

end FortyBoxGram
end
