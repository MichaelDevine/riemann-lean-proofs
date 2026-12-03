/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The actual finite divisor terms in the BHB mixed-shift series on eight rays. -/
import GramExponentialRays

noncomputable section
open Complex Filter Topology BHB.MTP
open scoped BigOperators ArithmeticFunction
namespace FortyBoxGram.CubicRays

def RegularRay (F : ℂ → ℂ → ℂ → ℂ → ℂ) : Prop :=
  Continuous (fun p : ℂ × ℂ × ℂ × ℂ => F p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
  ∀ r τ : ℝ, 0 < r → 0 < τ → -DDc r F = diff (ray τ F)

theorem ray_exponential (A N B W : ℂ) : RegularRay (exponential A N B W) := by
  exact ⟨by unfold exponential; fun_prop,fun _ _ h₁ h₂ => exponential_rule h₁ h₂ _ _ _ _⟩

theorem ray_scalar {f : ℂ → ℂ → ℂ → ℂ → ℂ} (hf : RegularRay f) (c : ℂ) :
    RegularRay (fun a n b w => c*f a n b w) := by
  refine ⟨continuous_const.mul hf.1,?_⟩
  intro r τ hr hτ
  rw [DDc_const_mul, ←mul_neg,hf.2 r τ hr hτ]
  unfold diff ray
  simp_rw [cc_const_mul τ 3]
  ring

theorem ray_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ → ℂ → ℂ → ℂ)
    (hf : ∀ i ∈ S, RegularRay (f i)) :
    RegularRay (fun a n b w => ∑ i ∈ S, f i a n b w) := by
  refine ⟨continuous_finset_sum _ (fun i hi => (hf i hi).1),?_⟩
  intro r τ hr hτ
  apply nodes_finset hr hτ _ f (fun i hi => (hf i hi).1.continuousOn) _ (fun i hi => (hf i hi).2 _ _ hr hτ)
  intro i hi A B C
  exact ((hf i hi).1.comp (by fun_prop : Continuous (fun z : ℂ => ((A+B)*z,B*z,C*z,B*z)))).continuousOn

private theorem exp_cpow (x s : ℂ) (hx : x ≠ 0) : x^s = exp (log x * s) := by
  rw [Complex.cpow_def_of_ne_zero hx]

private theorem atom {x y z k : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hk : k ≠ 0) (L μ : ℂ) :
    RegularRay (fun a n b w => k^(w/L) * (x^(-(a/L)) * (μ*y^(-(n/L))*z^(-(n/L)-(b/L))))) := by
  let A := -log x/L
  let N := -(log y+log z)/L
  let B := -log z/L
  let W := log k/L
  convert ray_scalar (ray_exponential A N B W) μ using 1
  funext a n b w
  rw [exp_cpow _ _ hk,exp_cpow _ _ hx,exp_cpow _ _ hy,exp_cpow _ _ hz]
  unfold exponential
  dsimp only [A,N,B,W]
  have e : -log x / L * a + -(log y+log z)/L*n + -log z/L*b+log k/L*w =
    log k*(w/L) + log x*(-(a/L)) + log y*(-(n/L)) + log z*(-(n/L)-(b/L)) := by ring
  rw [e,Complex.exp_add,Complex.exp_add,Complex.exp_add]
  ring

theorem scaled_ash_rays {k : ℂ} (hk : k ≠ 0) (L : ℂ) (M : ℕ) :
    RegularRay (fun a n b w => k^(w/L)*ash (a/L) (n/L) (b/L) M) := by
  unfold ash csh
  simp_rw [Finset.mul_sum]
  apply ray_sum M.divisors
  intro d hd
  apply ray_sum d.divisors
  intro j hj
  apply ray_sum j.divisors
  intro e he
  have hd0 := Nat.pos_of_mem_divisors hd
  have hj0 := Nat.pos_of_mem_divisors hj
  have he0 := Nat.pos_of_mem_divisors he
  have hdj : 0 < d/j := Nat.div_pos (Nat.le_of_dvd hd0 (Nat.dvd_of_mem_divisors hj)) hj0
  have hje : 0 < j/e := Nat.div_pos (Nat.le_of_dvd hj0 (Nat.dvd_of_mem_divisors he)) he0
  exact atom (by exact_mod_cast hdj.ne') (by exact_mod_cast hje.ne') (by exact_mod_cast he0.ne') hk _ _

#print axioms scaled_ash_rays
end FortyBoxGram.CubicRays
end
