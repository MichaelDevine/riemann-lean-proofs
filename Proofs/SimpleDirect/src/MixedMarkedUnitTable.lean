/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Closed physical marked means at the native rational taper scale. -/
import MixedMarkedUnitSlices
import MixedFreeRadialPower

noncomputable section
open MeasureTheory Polynomial Distinct67 Distinct67.WPD.MMAux
open FortyBoxMixedMoments
open scoped BigOperators
namespace FortyBoxMarked.Mixed

def radialAtom (g : ℝ → ℝ) (b c : ℕ) (z : ℝ×ℝ) :=
  ind z.1*ind z.2*(g (z.1+z.2)*(z.2^c*z.1^b))

theorem atom_integrable {g : ℝ → ℝ} (hc : Continuous g) {θ : ℝ}
    (hcut : ∀ t, θ ≤ t → g t=0) (b c : ℕ) : Integrable (radialAtom g b c) := by
  apply orthant_integrable (θ:=θ) (fun z => g (z.1+z.2)*(z.2^c*z.1^b)) (by fun_prop)
  intro a d ha hd hx
  simp [hcut _ hx.le]

theorem two_atom_split {g : ℝ → ℝ} (hc : Continuous g) {θ : ℝ} (hθ : 0≤θ)
    (hcut : ∀ t, θ ≤ t → g t=0) (p q : ℕ) :
    (1/2:ℝ)*(∫ z : ℝ×ℝ, ind z.1*ind z.2*
      (g (z.1+z.2)*(z.1^p*z.2^q+z.1^q*z.2^p))) =
      betaCoef p q * ∫ t in 0..θ, g t*t^(p+q+1) := by
  have e : (fun z : ℝ×ℝ => ind z.1*ind z.2*(g (z.1+z.2)*(z.1^p*z.2^q+z.1^q*z.2^p))) =
      fun z => radialAtom g p q z+radialAtom g q p z := by
    funext z; unfold radialAtom; ring
  rw [e,integral_add (atom_integrable hc hcut p q) (atom_integrable hc hcut q p)]
  simp only [radialAtom,orthant_radial _ _ g hc hθ hcut,beta_comm q p,Nat.add_comm q p]
  ring

theorem beta_zero (k : ℕ) : betaCoef k 0=1/((k:ℝ)+1) := by
  simp [betaCoef,Nat.factorial_succ]
  field_simp [Nat.factorial_ne_zero] <;> ring

theorem free_unshifted (n k : ℕ) :
    (∫ t in 0..(M40Mixed.θ:ℝ), Pc (X^(n+1)) (M40Mixed.θ:ℝ) t*t^k) =
        (M40Mixed.freeBeta k (n+1):ℝ) := by
  simpa [cutoffPower,show (0:ℝ)≤(M40Mixed.θ:ℝ) by norm_num [M40Mixed.θ,M40Ordinary.psi]] using
    nativeFreeRadial n k (s:=0) le_rfl

theorem markedMeanTwo (rh : RiemannHypothesis) (wt : BHB.Weight) (a b n : ℕ) :
    MomentLimit wt.toHeightWeight (fun T z =>
      (physicalDetector (.two a b) (X^(n+1)) (M40Mixed.θ:ℝ) T z).re)
      (M40Mixed.mixed [a,b] (n+1) .empty:ℝ) := by
  let θ := (M40Mixed.θ:ℝ)
  let P : Polynomial ℝ := X^(n+1)
  have hp : P.eval 0=0 := by simp [P]
  have hθ : 0<θ := by norm_num [θ,M40Mixed.θ,M40Ordinary.psi]
  have ht : θ<1/2 := by norm_num [θ,M40Mixed.θ,M40Ordinary.psi]
  have H := physicalMeanSlices rh wt (.two a b) P hp hθ ht
  simp only [markZero,markOne,markTwo,mul_zero,intervalIntegral.integral_zero,add_zero,zero_add] at H
  rw [two_atom_split (Pc_continuous P θ) hθ.le (fun t h => Pc_eq_zero hp hθ h)] at H
  rw [show a+1+(b+1)+1=a+b+3 by omega, free_unshifted n (a+b+3)] at H
  convert H using 2
  simp [M40Mixed.mixed,M40Mixed.part,M40Mixed.freeBeta,M40Mixed.fact,M40Mixed.unm,M40Mixed.oneMark,
    M40Mixed.twoMark,M40Mixed.trunc,betaCoef]
  ring_nf <;> simp

theorem markedMeanOne (rh : RiemannHypothesis) (wt : BHB.Weight) (a n : ℕ) :
    MomentLimit wt.toHeightWeight (fun T z =>
      (physicalDetector (.one a) (X^(n+1)) (M40Mixed.θ:ℝ) T z).re)
      (M40Mixed.mixed [a] (n+1) .empty:ℝ) := by
  let θ := (M40Mixed.θ:ℝ)
  let P : Polynomial ℝ := X^(n+1)
  let p := a+1
  have hp : P.eval 0=0 := by simp [P]
  have hθ : 0<θ := by norm_num [θ,M40Mixed.θ,M40Ordinary.psi]
  have ht : θ<1/2 := by norm_num [θ,M40Mixed.θ,M40Ordinary.psi]
  have H := physicalMeanSlices rh wt (.one a) P hp hθ ht
  simp only [markZero,markOne,markTwo,mul_zero,zero_add] at H
  have hr := two_atom_split (Pc_continuous P θ) hθ.le (fun t h => Pc_eq_zero hp hθ h) p 0
  simp only [pow_zero,one_mul,mul_one,Nat.add_zero,beta_zero] at hr
  rw [hr] at H
  have e (t : ℝ) : Pc P θ t*(1-t/2)*t^p =
      Pc P θ t*t^p - (1/2)*(Pc P θ t*t^(p+1)) := by rw [pow_succ]; ring
  have ci (j : ℕ) : Continuous (fun t => Pc P θ t*t^j) := (Pc_continuous P θ).mul (continuous_id.pow j)
  have I : (∫ t in 0..θ, Pc P θ t*(1-t/2)*t^p) =
      (M40Mixed.freeBeta p (n+1):ℝ) - (1/2)*(M40Mixed.freeBeta (p+1) (n+1):ℝ) := by
    simp_rw [e]
    rw [intervalIntegral.integral_sub (f:=fun t=>Pc P θ t*t^p) (g:=fun t=>(1/2)*(Pc P θ t*t^(p+1)))
      ((ci _).intervalIntegrable _ _) ((continuous_const.mul (ci _)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,free_unshifted,free_unshifted]
  rw [I,free_unshifted] at H
  convert H using 2
  simp [M40Mixed.mixed,M40Mixed.part,M40Mixed.unm,M40Mixed.oneMark,M40Mixed.trunc,p]
  push_cast
  field_simp <;> ring

#print axioms markedMeanOne
#print axioms markedMeanTwo
end FortyBoxMarked.Mixed
end
