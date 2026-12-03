/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Explicit radial integrations with arbitrary shared coordinates and up to
   two labelled free primes. Includes the signed one-prime compensation. -/
import MixedMarkedOrthant

noncomputable section
open MeasureTheory Polynomial Distinct67.WPD.MMAux FortyBoxMixedMoments
namespace FortyBoxMarked.Mixed

def radialMoment (θ : ℝ) (g : ℝ → ℝ) (k : ℕ) :=
  ∫ t in 0..θ, g t*t^k

def isolatedFree (l : Label) (g : ℝ → ℝ) (θ v z : ℝ) : ℝ :=
  g 0 * ((1-v)^2/2-z)*markZero l +
  (∫ t in 0..θ, g t*(1-v-t/2)*markOne l t) +
  (1/2)*(∫ w : ℝ×ℝ, ind w.1*ind w.2*(g (w.1+w.2)*markTwo l w.1 w.2))

theorem isolated_empty {g : ℝ → ℝ} (hc : Continuous g) {θ : ℝ} (hθ : 0≤θ)
    (hcut : ∀ t, θ ≤ t → g t=0) (v z : ℝ) :
    isolatedFree .empty g θ v z =
      g 0*((1-v)^2/2-z) + (1-v)*radialMoment θ g 0 := by
  have h2 := orthant_radial 0 0 g hc hθ hcut
  simp only [pow_zero,one_mul,mul_one,Nat.zero_add,Nat.reduceAdd,pow_one] at h2
  unfold isolatedFree markTwo markZero markOne
  simp only [mul_one]
  rw [h2]
  have he t : g t*(1-v-t/2) = (1-v)*g t - (1/2)*(g t*t) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub (f:=fun t=>(1-v)* g t) (g:=fun t=>(1/2)*(g t*t))
    ((continuous_const.mul hc).intervalIntegrable _ _) ((continuous_const.mul (hc.mul continuous_id)).intervalIntegrable _ _)]
  simp [radialMoment,betaCoef,intervalIntegral.integral_const_mul] <;> ring

theorem isolated_one {g : ℝ → ℝ} (hc : Continuous g) {θ : ℝ} (hθ : 0≤θ)
    (hcut : ∀ t, θ ≤ t → g t=0) (v z : ℝ) (a : ℕ) :
    isolatedFree (.one a) g θ v z =
      (1-v)*radialMoment θ g (a+1) -
        (a:ℝ)/(2*((a:ℝ)+2))*radialMoment θ g (a+2) := by
  have h2 := two_atom_split hc hθ hcut (a+1) 0
  simp only [pow_zero,one_mul,mul_one,Nat.add_zero,beta_zero] at h2
  unfold isolatedFree markZero markTwo markOne
  simp only [mul_zero,zero_add]
  rw [h2]
  have h1 (t : ℝ) : g t*(1-v-t/2)*t^(a+1) =
      (1-v)*(g t*t^(a+1)) - (1/2)*(g t*t^(a+2)) := by rw [show t^(a+2)=t^(a+1)*t by ring]; ring
  simp_rw [h1]
  have ci (k : ℕ) : Continuous (fun t=>g t*t^k) := hc.mul (continuous_id.pow k)
  rw [intervalIntegral.integral_sub (f:=fun t=>(1-v)*(g t*t^(a+1))) (g:=fun t=>(1/2)*(g t*t^(a+2)))
    ((continuous_const.mul (ci _)).intervalIntegrable _ _) ((continuous_const.mul (ci _)).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul,radialMoment,Nat.cast_add,Nat.cast_one]
  field_simp <;> ring

theorem isolated_two {g : ℝ → ℝ} (hc : Continuous g) {θ : ℝ} (hθ : 0≤θ)
    (hcut : ∀ t, θ ≤ t → g t=0) (v z : ℝ) (a b : ℕ) :
    isolatedFree (.two a b) g θ v z =
      betaCoef (a+1) (b+1)*radialMoment θ g (a+b+3) := by
  simp only [isolatedFree,markZero,markOne,markTwo,mul_zero,intervalIntegral.integral_zero,add_zero,zero_add]
  rw [two_atom_split hc hθ hcut,show a+1+(b+1)+1=a+b+3 by omega]; rfl

def nativeFree (n : ℕ) (s : ℝ) (k : ℕ) :=
  (M40Mixed.freeBeta k (n+1):ℝ)*cutoffPower (M40Mixed.θ:ℝ) s (k+(n+1)+1)

def computedFree (l : Label) (n : ℕ) (s v z : ℝ) : ℝ :=
  match l with
  | .empty => Pc (X^(n+1)) (M40Mixed.θ:ℝ) s*((1-v)^2/2-z) + (1-v)*nativeFree n s 0
  | .one a => (1-v)*nativeFree n s (a+1) - (a:ℝ)/(2*((a:ℝ)+2))*nativeFree n s (a+2)
  | .two a b => betaCoef (a+1) (b+1)*nativeFree n s (a+b+3)

theorem computedFree_eq (l : Label) (n : ℕ) (s v z : ℝ) (hs : 0 ≤ s) :
    isolatedFree l (fun t=>Pc (X^(n+1)) (M40Mixed.θ:ℝ) (s+t)) (M40Mixed.θ:ℝ) v z =
      computedFree l n s v z := by
  let θ := (M40Mixed.θ:ℝ)
  let P : Polynomial ℝ := X^(n+1)
  let g := fun t : ℝ => Pc P θ (s+t)
  have hP : P.eval 0=0 := by simp [P]
  have ht : 0<θ := by norm_num [θ,M40Mixed.θ,M40Ordinary.psi]
  have hc : Continuous g := Pc_shift_continuous _ _ _
  have hcut : ∀ t, θ ≤ t → g t=0 := fun t h => Pc_eq_zero hP ht (by linarith)
  have rad (k : ℕ) : radialMoment θ g k=nativeFree n s k := nativeFreeRadial n k hs
  change isolatedFree l g θ v z = _
  cases l with
  | empty => rw [isolated_empty hc ht.le hcut,rad]; simp [computedFree,g,θ,P]
  | one a => rw [isolated_one hc ht.le hcut,rad,rad]; rfl
  | two a b => rw [isolated_two hc ht.le hcut,rad]; rfl

#print axioms computedFree_eq
end FortyBoxMarked.Mixed
end
