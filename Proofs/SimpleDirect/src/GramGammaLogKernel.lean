/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramGammaInSS
import GramNativeResidues

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open Complex BHB.MTP
noncomputable section
namespace FortyBoxGram.Native

private theorem log_quotient {i d : ℕ} (hi : 0 < i) (hd : 0 < d) (hdi : d ∣ i) :
    (Real.log (i/d:ℕ):ℂ) = (Real.log i:ℂ) - (Real.log d:ℂ) := by
  have he := Nat.mul_div_cancel' hdi
  have hq : 0 < i/d := by
    by_contra! h
    have hz : i/d = 0 := Nat.le_zero.mp h
    rw [hz,mul_zero] at he
    omega
  have hf : (d:ℝ)*(i/d:ℕ) = i := by exact_mod_cast he
  have hl := Real.log_mul (by exact_mod_cast hd.ne' : (d:ℝ)≠0)
    (by exact_mod_cast hq.ne' : ((i/d:ℕ):ℝ)≠0)
  rw [hf] at hl
  exact_mod_cast (show Real.log (i/d:ℕ) = Real.log i-Real.log d by linarith)

/-- The finite Mellin moment's gamma specialization is precisely the
exponential generating function on the two native BHB coprime logs. -/
theorem gamma_log_kernel {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (a b : ℂ) :
    ((i.gcd j:ℕ):ℂ)^(1+a+b)*(i:ℂ)^(-1-a)*(j:ℂ)^(-1-b) =
      ((i.gcd j:ℕ):ℂ)/((i:ℂ)*(j:ℂ)) *
        exp (-a*(Real.log (BHB.M2.aOf i j):ℂ)-b*(Real.log (BHB.M2.qOf i j):ℂ)) := by
  let d := i.gcd j
  have hd : 0<d := Nat.gcd_pos_of_pos_right _ hj
  have h₁ := log_quotient hi hd (Nat.gcd_dvd_left i j)
  have h₂ := log_quotient hj hd (Nat.gcd_dvd_right i j)
  have he (k : ℕ) (hk : 0<k) : exp (Real.log k : ℂ) = k := by
    rw [Complex.natCast_log,Complex.exp_log (Nat.cast_ne_zero.mpr hk.ne')]
  have hc : (d:ℂ)/((i:ℂ)*(j:ℂ)) = exp ((Real.log d:ℂ)-(Real.log i:ℂ)-(Real.log j:ℂ)) := by
    rw [Complex.exp_sub,Complex.exp_sub,he d hd,he i hi,he j hj]; ring
  change (d:ℂ)^(1+a+b)*(i:ℂ)^(-1-a)*(j:ℂ)^(-1-b) =
    (d:ℂ)/((i:ℂ)*(j:ℂ)) * exp (-a*(Real.log (i/d:ℕ):ℂ)-b*(Real.log (j/d:ℕ):ℂ))
  rw [SK.natCast_cpow_eq hd,SK.natCast_cpow_eq hi,SK.natCast_cpow_eq hj,hc,h₁,h₂,
    ←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1
  ring

theorem gamma_SS_on_logs (g : FortyBoxMellin.Family) (y : ℝ) (a b : ℂ) :
    FortyBoxMellin.BHB.MTP.SS g y 0 (a+b) 0 0 a =
      ∑ i ∈ Finset.Icc 1 ⌊y⌋₊, ∑ j ∈ Finset.Icc 1 ⌊y⌋₊,
        (((μ i:ℝ)*g.taper y i*((μ j:ℝ)*g.taper y j):ℝ):ℂ) *
          (((i.gcd j:ℕ):ℂ)/((i:ℂ)*(j:ℂ)) *
            exp (-a*(Real.log (BHB.M2.aOf i j):ℂ)-b*(Real.log (BHB.M2.qOf i j):ℂ))) := by
  rw [gamma_is_SS]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [gamma_log_kernel (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1]

end FortyBoxGram.Native
end
