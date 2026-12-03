/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Physical free-prime integration for any number of shared logarithms, at
   the full range of shifts and all monomial taper degrees. -/
import MixedPhysicalUnit
import ReflectedOrthant

noncomputable section
open MeasureTheory Polynomial Distinct67.WPD.MMAux
open scoped BigOperators
namespace FortyBoxMarked.Mixed

def cutoffPower (θ s : ℝ) (j : ℕ) : ℝ :=
  if s ≤ θ then (1-s/θ)^j else 0

theorem powerFreeRadial (n k : ℕ) {θ s : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s) :
    (∫ t in 0..θ, Pc (X^(n+1)) θ (s+t) * t^k) =
      θ^(k+1)*FortyBoxMixedMoments.betaCoef k (n+1)*cutoffPower θ s (k+(n+1)+1) := by
  let j := n+1
  have hj : (X^j : Polynomial ℝ).eval 0 = 0 := by simp [j]
  let f := fun t : ℝ => Pc (X^j) θ (s+t)*t^k
  have hc : Continuous f := (Pc_shift_continuous _ _ _).mul (continuous_id.pow k)
  have vanish {a b : ℝ} (hab : a ≤ b) (hcut : θ ≤ s+a) : (∫ t in a..b, f t)=0 := by
    rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) (fun t ht => ?_),intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hab] at ht
    dsimp [f]; rw [Pc_eq_zero hj hθ (by linarith [ht.1]),zero_mul]
  by_cases h : s ≤ θ
  · rw [cutoffPower,if_pos h]
    let r := θ-s
    have hr : 0 ≤ r := sub_nonneg.mpr h
    have hrθ : r ≤ θ := by dsimp [r]; linarith
    change (∫ t in 0..θ, f t) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (b:=r) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      vanish hrθ (by dsimp [r]; linarith),add_zero]
    have g (t : ℝ) (ht : t ∈ Set.uIcc 0 r) :
        f t = (θ^j)⁻¹ * ((r-t)^j*t^k) := by
      rw [Set.uIcc_of_le hr] at ht
      have ha : 0 ≤ s+t := by linarith [ht.1]
      have hb : s+t ≤ θ := by dsimp [r] at ht; linarith [ht.2]
      have eq : (1-(s+t)/θ)=(r-t)/θ := by dsimp [r]; field_simp; ring
      dsimp [f]
      rw [← Pc_eq hj hθ ha,Distinct67.Ptilde,if_pos ⟨ha,hb⟩]
      simp only [eval_pow,eval_X,eq,div_pow]; ring
    rw [intervalIntegral.integral_congr g,intervalIntegral.integral_const_mul,
      FortyBoxMixedMoments.beta_integral]
    have corr : (1-s/θ)=r/θ := by dsimp [r]; field_simp
    rw [corr,div_pow]
    have hex : k+(n+1)+1=(k+1)+j := by dsimp [j]; omega
    rw [hex,pow_add θ]
    dsimp [FortyBoxMixedMoments.betaCoef,j]
    field_simp [hθ.ne'] <;> ring
  · have v := vanish hθ.le (by linarith : θ ≤ s+0)
    simpa only [f,j,cutoffPower,if_neg h,mul_zero] using v

theorem nativeFreeRadial (n k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ t in 0..(M40Mixed.θ:ℝ), Pc (X^(n+1)) (M40Mixed.θ:ℝ) (s+t) * t^k) =
       (M40Mixed.freeBeta k (n+1):ℝ)*cutoffPower (M40Mixed.θ:ℝ) s (k+(n+1)+1) := by
  rw [powerFreeRadial n k (by norm_num [M40Mixed.θ,M40Ordinary.psi]) hs]
  simp [M40Mixed.freeBeta,M40Mixed.fact,FortyBoxMixedMoments.betaCoef]
  ring_nf <;> simp

#print axioms nativeFreeRadial
end FortyBoxMarked.Mixed
end
