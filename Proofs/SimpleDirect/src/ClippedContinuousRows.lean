/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
The continuous reflected-response functional used for fixed-polynomial limits.
-/
import ClippedClosure
import ClippedResidualInput

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace FortyBoxSpline
open FortyBoxClipped M40Ordinary

def restrictUnit (f : ℝ → ℝ) (hf : Continuous f) : Slope :=
  ⟨fun x => f x, hf.comp continuous_subtype_val⟩

def extendUnit (f : Slope) (x : ℝ) : ℝ := f (Set.projIcc 0 1 zero_le_one x)
private theorem cont_extend (f : Slope) : Continuous (extendUnit f) :=
  f.continuous.comp continuous_projIcc

def integralLinear : Slope →ₗ[ℝ] ℝ where
  toFun f := ∫ x in (0:ℝ)..1, extendUnit f x
  map_add' f g := intervalIntegral.integral_add
    ((cont_extend f).intervalIntegrable ..) ((cont_extend g).intervalIntegrable ..)
  map_smul' c f := intervalIntegral.integral_const_mul _ _

def integralUnit : Slope →L[ℝ] ℝ := integralLinear.mkContinuous 1 (by
  intro f
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (1:ℝ))
    (C := ‖f‖) (f := extendUnit f) (fun x _ => f.norm_coe_le_norm _)
  change ‖∫ x in (0:ℝ)..1, extendUnit f x‖ ≤ 1*‖f‖
  simpa using h)

def against (g : Slope) : Slope →L[ℝ] ℝ :=
  integralUnit.comp ((ContinuousLinearMap.mul ℝ Slope) g)

theorem against_restrict (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    against (restrictUnit g hg) (restrictUnit f hf) = pairing f g := by
  change (∫ x in (0:ℝ)..1,
    g (Set.projIcc 0 1 zero_le_one x) * f (Set.projIcc 0 1 zero_le_one x)) = _
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  change g (Set.projIcc 0 1 zero_le_one x)*f (Set.projIcc 0 1 zero_le_one x) = f x*g x
  rw [Set.projIcc_of_mem _ hx]
  change g x * f x = f x * g x
  ring

private theorem raw_cont (k p : ℕ) : Continuous (rawPow k p) := by unfold rawPow; fun_prop

def wordFunctional (w : Word) : Slope →L[ℝ] ℝ :=
  ∑ e ∈ grid, (wordResponse (pick e) w : ℝ) • against (restrictUnit
    (rawPow e.1 e.2) (raw_cont e.1 e.2))

theorem word_action (w : Word) (f : ℝ → ℝ) (hf : Continuous f) :
    wordFunctional w (restrictUnit f hf) =
      ∑ e ∈ grid, pairing f (rawPow e.1 e.2)*(wordResponse (pick e) w : ℝ) := by
  simp only [wordFunctional,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,against_restrict]
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem zero_degree_column (w : Word) (k : ℕ) (hk : 20≠k) :
    wordResponse (pick (k,0)) w = 0 := by
  cases w <;> simp [wordResponse,partResponse,cutResponse,oneR,twoR,applyCorner,pick,hk,
    List.range_succ,Nat.add_assoc]

private theorem monomial_pair (k n p : ℕ) (hk : k≤20) :
    ((n:ℝ)+1)*pairing (fun x => x^n) (rawPow k (p+1)) =
      (onMonomial n k (p+1) : ℝ) := by
  rw [pairing_symm]
  change ((n:ℝ)+1)*(∫ x in (0:ℝ)..1, (max ((M40Clipped.endpoint k:ℝ)-x) 0)^(p+1)*x^n) = _
  rw [raw_monomial _ _ _ hk,← monomialMoment_eq]
  simp [onMonomial,M40Clipped.endpoint]

private theorem constant_pair (n : ℕ) :
    ((n:ℝ)+1)*pairing (fun x => x^n) (rawPow 20 0) = (onMonomial n 20 0 : ℝ) := by
  have hβ : (∫ x in (0:ℝ)..1, x^n) = (betaQ 1 n 0 : ℝ) := by
    simpa using betaQ_spec 1 n 0
  have hbase : ((20:ℕ):ℚ)/20=1 := by norm_num
  simp [pairing,rawPow,onMonomial,hbase,hβ]

/-- Every published monomial against this continuous functional recovers
its reflected arithmetic row, at arbitrary taper degree. -/
theorem functional_monomial (w : Word) (n : ℕ) :
    ((n:ℝ)+1)*wordFunctional w (restrictUnit (fun x => x^n) (continuous_id.pow n)) =
      (M40Mixed.mixed [] (n+1) w : ℝ) := by
  rw [word_action, Finset.mul_sum,← word_response_monomial,word_expands_at w (onMonomial n)]
  push_cast
  apply Finset.sum_congr rfl
  intro e he
  have hbound := (Finset.mem_product.mp he).1
  have hk : e.1 ≤ 20 := by have h := Finset.mem_range.mp hbound; omega
  obtain ⟨k,p⟩ := e
  cases p with
  | zero =>
    by_cases hk' : 20=k
    · subst k
      rw [← mul_assoc,constant_pair]
    · rw [zero_degree_column w k hk']
      push_cast <;> ring
  | succ p =>
    rw [← mul_assoc,monomial_pair k n p hk]

/-- Evaluation of the very same functional at each clipped residual. -/
theorem functional_residual (w : Word) (d q : ℕ) (hd : d≤20) (hq : q+1≤5) :
    wordFunctional w (restrictUnit (remnant d q) (cont_remnant d q)) =
      (wordResponse (tabInput (d,q+1)) w : ℝ) := by
  rw [word_action,word_expands_at w (tabInput (d,q+1))]
  push_cast
  apply Finset.sum_congr rfl
  intro e he
  have hh := Finset.mem_product.mp he
  have ha := Finset.mem_range.mp hh.1
  have hb := Finset.mem_range.mp hh.2
  rw [residual_input d q e.1 e.2 hd hq (by omega) (by omega)]

end FortyBoxSpline
end
