/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import LocalisedPublic

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open Complex
noncomputable section
namespace FortyBoxGram.Physical

abbrev monoNorm (j : ℕ) : ℝ := ((j:ℝ)+1)^2

/-- The unmarked finite coprime sum remaining after all physical marks
have been peeled. Here j + 1 is the actual taper degree. -/
def monoSum (j : ℕ) (y : ℝ) (n : ℕ) (C : ℕ → ℂ) : ℂ :=
  ∑ k ∈ (Finset.Icc 1 ⌊y/n⌋₊).filter (fun k => Nat.Coprime k n),
    (μ k:ℂ)*C k*(((Real.log (y/(n*k:ℕ))/Real.log y)^(j+1):ℝ):ℂ)

private theorem mono_eval (j : ℕ) (v : ℝ) :
    ((v^(j+1):ℝ):ℂ) =
      (monoNorm j:ℂ) * (((Distinct67.WPC.monoTap j).P.eval v:ℝ):ℂ) := by
  change _ = (monoNorm j:ℂ)*((Distinct67.WPC.monoP j).eval v:ℝ)
  rw [Distinct67.WPC.monoP_eval,← Complex.ofReal_mul]
  congr 1
  have h : ((j:ℝ)+1)^2 ≠ 0 := by positivity
  dsimp only [monoNorm]
  field_simp

theorem monoSum_A (j : ℕ) (y : ℝ) (n : ℕ) (s : ℂ) :
    monoSum j y n (fun k => (k:ℂ)^(-1-s)) =
      (monoNorm j:ℂ)*Distinct67.WPC.BHB.MTP.AAn (Distinct67.WPC.monoTap j) y s n := by
  unfold monoSum Distinct67.WPC.BHB.MTP.AAn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Distinct67.WPC.BHB.MTP.Pm Distinct67.WPC.BHB.Ppoly
  rw [mono_eval j]
  ring

theorem monoSum_Q (j : ℕ) (y : ℝ) (n : ℕ) (e α ν β w : ℂ) :
    monoSum j y n (fun k => (∏ p ∈ k.primeFactors, BHB.MTP.taup e α ν β w p)/(k:ℂ)) =
      (monoNorm j:ℂ)*Distinct67.WPC.BHB.MTP.QQn (Distinct67.WPC.monoTap j) y e α ν β w n := by
  unfold monoSum Distinct67.WPC.BHB.MTP.QQn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Distinct67.WPC.BHB.MTP.Pm Distinct67.WPC.BHB.Ppoly
  rw [mono_eval j]
  ring

private theorem monoNorm_norm (j : ℕ) : ‖(monoNorm j:ℂ)‖ = monoNorm j := by
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

/-- Uniform under RH in every surviving modulus, including n = floor y. -/
theorem mono_A_asymp (hRH : RiemannHypothesis) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 2 ≤ y → ∀ s : ℂ, ‖s‖*Real.log y ≤ 1/10 →
    ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ y →
      ‖monoSum j y n (fun k => (k:ℂ)^(-1-s)) -
        (monoNorm j:ℂ)*((((n:ℝ)/φ n:ℝ):ℂ)*
          Distinct67.WPC.BHB.MTP.AAm (Distinct67.WPC.monoTap j) (Real.log y) s (Real.log (y/n)))‖ ≤
        C*BHB.MTP.errA y n := by
  obtain ⟨C₀,hM⟩ := BHB.MT.mobiusHyp_of_RH hRH
  obtain ⟨C,hC,h⟩ := Distinct67.WPC.BHB.MTP.AAn_asymp (Distinct67.WPC.monoTap j) hM
  refine ⟨monoNorm j*C,mul_nonneg (sq_nonneg _) hC,?_⟩
  intro y hy s hs n hn hny
  rw [monoSum_A,←mul_sub,norm_mul,monoNorm_norm]
  calc _ ≤ monoNorm j * (C*(BHB.mobiusF (1/32) n *
      (((n:ℝ)/y)^(1/32:ℝ)/Real.log y + 1/Real.log y^2))) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact (h y hy s hs n hn hny).trans_eq (by ring)
       _ = _ := by unfold BHB.MTP.errA; ring

/-- The independent five-shift public estimate for precisely the same
physical monomial after peeling, including the varpi(n) error. -/
theorem mono_Q_asymp (hRH : RiemannHypothesis) (j : ℕ) :
    ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0<ρ → ρ*Real.log y ≤ 1/100 →
    ∀ e α ν β w : ℂ, ‖e‖≤6*ρ → ‖α‖≤ρ → ‖ν‖≤ρ → ‖β‖≤ρ → ‖w‖≤ρ →
    ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ y →
      ‖monoSum j y n (fun k => (∏ p ∈ k.primeFactors, BHB.MTP.taup e α ν β w p)/(k:ℂ)) -
        (monoNorm j:ℂ)*((((n:ℝ)/φ n:ℝ):ℂ)*
          Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) (Real.log y) e α ν β w
            (Real.log (y/n)))‖ ≤ C*BHB.MTP.errQ y ρ n := by
  obtain ⟨C₀,hM⟩ := BHB.MT.mobiusHyp_of_RH hRH
  obtain ⟨C,y₀,hC,h⟩ := Distinct67.WPC.BHB.MTP.QQn_asymp (Distinct67.WPC.monoTap j) hM
  refine ⟨monoNorm j*C,y₀,mul_nonneg (sq_nonneg _) hC,?_⟩
  intro y hy ρ hρ hl e α ν β w he hα hν hβ hw n hn hny
  rw [monoSum_Q,←mul_sub,norm_mul,monoNorm_norm]
  have hlim := mul_le_mul_of_nonneg_left (h y hy ρ hρ hl e α ν β w he hα hν hβ hw n hn hny)
    (sq_nonneg ((j:ℝ)+1))
  refine hlim.trans_eq ?_
  unfold BHB.MTP.errQ BHB.MTP.errA
  ring

end FortyBoxGram.Physical
end
