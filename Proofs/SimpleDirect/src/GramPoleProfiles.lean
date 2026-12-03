/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPublicMonomial
import GramPhysicalPoleKernel

open MeasureTheory BHB.MTP Complex
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Native
open Physical

def derivMon (j : ℕ) (θ v : ℝ) : ℂ := ((j:ℂ)+1)*(v:ℂ)^j/(θ:ℂ)^(j+1)
def valMon (j : ℕ) (θ v : ℝ) : ℂ := (v:ℂ)^(j+1)/(θ:ℂ)^(j+1)
def primMon (j : ℕ) (θ v : ℝ) : ℂ := (v:ℂ)^(j+2)/(((j:ℂ)+2)*(θ:ℂ)^(j+1))

theorem pole_left_monomial (j : ℕ) {θ : ℝ} (hθ : 0 < θ) (b : ℂ) (v : ℝ) :
    (monoNorm j:ℂ)*Distinct67.WPC.BHB.MTP.AAm (Distinct67.WPC.monoTap j) θ b v =
    derivMon j θ v+b*valMon j θ v := by
  change (monoNorm j:ℂ)*((((Distinct67.WPC.monoP j).derivative.eval (v/θ)/θ:ℝ):ℂ) +
    b*(((Distinct67.WPC.monoP j).eval (v/θ):ℝ):ℂ)) = _
  rw [Distinct67.WPC.monoP_deriv_eval,Distinct67.WPC.monoP_eval]
  simp only [derivMon,valMon,monoNorm,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  have hj : (j:ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : (j:ℝ)+1 ≠ 0)
  have ht : (θ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  rw [div_pow,div_pow,pow_succ (θ:ℂ) j]
  field_simp [hj,ht] <;> ring

private theorem integrate_affine (j : ℕ) {v : ℝ} (hv : 0 ≤ v) (a c : ℂ) :
    ∫ t in (0:ℝ)..v, (((v-t)^j:ℝ):ℂ)*(a+c+(a*c)*(t:ℂ)) =
      (a+c)*((∫ t in (0:ℝ)..v, (v-t)^j):ℝ) + (a*c)*((∫ t in (0:ℝ)..v, t*(v-t)^j):ℝ) := by
  let F := fun t : ℝ => ((((v-t)^j:ℝ):ℂ))
  let G := fun t : ℝ => ((t*(v-t)^j:ℝ):ℂ)
  have he (t : ℝ) : F t*(a+c+(a*c)*(t:ℂ)) = (a+c)*F t+(a*c)*G t := by
    dsimp [F,G]; push_cast; ring
  change (∫ t in (0:ℝ)..v, F t*(a+c+(a*c)*(t:ℂ))) = _
  simp_rw [he]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  · simp only [F,G,intervalIntegral.integral_ofReal]
  · exact (show Continuous (fun t : ℝ => (a+c)*F t) by dsimp [F]; fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun t : ℝ => (a*c)*G t) by dsimp [G]; fun_prop).intervalIntegrable _ _

/-- The three-pole QQm integral at a monomial is its derivative, value,
and primitive, each with its exact physical normalization. -/
theorem affine_QQm (j : ℕ) {θ v : ℝ} (hθ : 0 < θ) (hv : 0 ≤ v) (e α ν β w a c : ℂ)
    (hd : ∀ t, 0 ≤ t → Dker e α ν β w t = a+c+a*c*(t:ℂ)) :
    (monoNorm j:ℂ)*Distinct67.WPC.BHB.MTP.QQm (Distinct67.WPC.monoTap j) θ e α ν β w v =
      derivMon j θ v+(a+c)*valMon j θ v+(a*c)*primMon j θ v := by
  let n := (j:ℂ)+1
  let C := ((θ:ℂ)^j*n)⁻¹
  let d := fun x : ℝ => (((Distinct67.WPC.monoP j).derivative.eval (x/θ):ℝ):ℂ)
  have hder (x : ℝ) : d x = C*(x:ℂ)^j := by
    dsimp only [d,C,n]
    rw [Distinct67.WPC.monoP_deriv_eval]
    push_cast
    rw [div_pow,mul_inv_rev]
    ring
  change (monoNorm j:ℂ)*(((1/θ:ℝ):ℂ)*(d v + ∫ t in (0:ℝ)..v, d (v-t)*Dker e α ν β w t)) = _
  have hi : (∫ t in (0:ℝ)..v, d (v-t)*Dker e α ν β w t) =
      C*((a+c)*((∫ t in (0:ℝ)..v, (v-t)^j):ℝ) + (a*c)*((∫ t in (0:ℝ)..v, t*(v-t)^j):ℝ)) := by
    rw [←integrate_affine j hv a c,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 := (Set.uIcc_of_le hv ▸ ht : t ∈ Set.Icc 0 v).1
    dsimp only
    rw [hder,hd t ht0]
    push_cast
    ring
  rw [hi,hder]
  obtain ⟨h0,h1⟩ := derivative_integrals j hv
  have n0 : (j:ℝ)+1 ≠ 0 := by positivity
  have n1 : (j:ℝ)+2 ≠ 0 := by positivity
  have H0 : (∫ t in (0:ℝ)..v, (v-t)^j) = v^(j+1)/((j:ℝ)+1) :=
    (eq_div_iff n0).mpr (by rw [mul_comm]; exact h0)
  have H1 : (∫ t in (0:ℝ)..v, t*(v-t)^j) = (v^(j+2)/((j:ℝ)+2))/((j:ℝ)+1) :=
    (eq_div_iff n0).mpr (by rw [mul_comm]; exact h1)
  rw [H0,H1]
  dsimp only [C,n,monoNorm,derivMon,valMon,primMon]
  push_cast
  have hθc : (θ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ.ne'
  have hn0 : (j:ℂ)+1 ≠ 0 := by exact_mod_cast n0
  have hn1 : (j:ℂ)+2 ≠ 0 := by exact_mod_cast n1
  simp only [pow_succ (θ:ℂ) j]
  field_simp [hθc,hn0,hn1] <;> ring

end FortyBoxGram.Native
end
