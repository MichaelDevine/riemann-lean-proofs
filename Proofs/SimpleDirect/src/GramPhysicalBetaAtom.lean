/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramBudgetCanonical
import GramShapeCoefficient
open MeasureTheory Filter Set Complex BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open Native

/-- A single physical Taylor monomial with all actual common and
side-only cutoff faces gives the certificate's rational beta atom. -/
theorem actual_beta {D : ℕ} {θ : ℚ} (hθ : 0<θ) (S T : Finset (Fin D)) (hcov : ∀ i,i∈S ∨ i∈T)
    (p : Fin D → ℕ) (a b m n : ℕ) :
    let l := fun i => p (leftNumber S T i).1.1
    let r := fun i => p (rightNumber S i).1
    let h := fun i => p (commonNumber S T i).1.1
    endpointCoef a m θ*endpointCoef b n θ*budgetCell θ S T p m n =
      axisFac l*axisFac r*axisFac h*
        ((FortyBoxGram.betaValue a b ((a:ℤ)-(axisDegree l+m)) ((b:ℤ)-(axisDegree r+n)) (axisDegree h+1) θ:ℚ):ℝ) := by
  have ht : 0≤(θ:ℝ) := by exact_mod_cast hθ.le
  rw [budget_evaluation ht S T hcov p m n]
  apply grouped_beta _ _ _ _ _ _ _ hθ

/-- The Cauchy-extracted physical cell is linear in finite monomials of
the endpoint budgets and physical prime coordinates. This special case
uses one monomial; sums can be integrated termwise. -/
def budgetField {d : ℕ} (θ : ℝ) (S T : Finset (Fin d)) (b : Fin d → ℕ) (H : (Fin d → ℝ) → ℝ → ℂ) :=
  ∫ x in cube d θ,((∏ i,(max 0 (x i))^(b i+1):ℝ):ℂ)*(∫ v in (0:ℝ)..max 0 (min (remLog θ S x) (remLog θ T x)),H x v)

theorem field_monomial {d : ℕ} (θ : ℝ) (S T : Finset (Fin d)) (b t : Fin d → ℕ)
    (H : (Fin d → ℝ) → ℝ → ℂ) (c : ℂ) (m j : ℕ)
    (hc : ∀ x∈cube d θ,∀ v∈uIcc 0 (max 0 (min (remLog θ S x) (remLog θ T x))),
      H x v =
        c*((∏ i,(x i)^(t i):ℝ):ℂ)*((remLog θ S x-v:ℝ):ℂ)^m*((remLog θ T x-v:ℝ):ℂ)^j) :
    budgetField θ S T b H =
      c*(budgetCell θ S T (fun i => b i+1+t i) m j:ℝ) := by
  unfold budgetField budgetCell
  rw [←integral_complex_ofReal,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  let V := max 0 (min (remLog θ S x) (remLog θ T x))
  let M := ∏ i,(x i)^(b i+1)
  let N := ∏ i,(x i)^(t i)
  let F := fun v : ℝ => (remLog θ S x-v)^m*(remLog θ T x-v)^j
  have hM : (∏ i,(max 0 (x i))^(b i+1))=M := Finset.prod_congr rfl fun i _ => by rw [max_eq_right (show 0≤x i from hx.1 i)]
  have hN : (∏ i,(x i)^(b i+1+t i))=M*N := by simp only [M,N,pow_add,Finset.prod_mul_distrib]
  have h1 : (∫ v in (0:ℝ)..V,H x v) =
      (c*(N:ℂ))*((∫ v in (0:ℝ)..V,F v):ℝ) := by
    rw [←intervalIntegral.integral_ofReal,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    have hval := hc x hx v hv
    dsimp only [F,N] at *
    rw [hval,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]; ring
  change ((∏ i,(max 0 (x i))^(b i+1):ℝ):ℂ)*(∫ v in (0:ℝ)..V,H x v)=
    c*(((∏ i,(x i)^(b i+1+t i))*(∫ v in (0:ℝ)..V,F v):ℝ):ℂ)
  rw [hM,hN,h1,Complex.ofReal_mul,Complex.ofReal_mul]; ring

theorem local_monomial {d : ℕ} (θ : ℝ) (S T : Finset (Fin d)) (b t : Fin d → ℕ)
    (A Q : ℂ → ℝ → ℂ) (K : ℂ → (Fin d → ℝ) → ℂ) (r : ℝ) (n : ℕ) (k c : ℂ) (m j : ℕ)
    (hc : ∀ x∈cube d θ,∀ v∈uIcc 0 (max 0 (min (remLog θ S x) (remLog θ T x))),
      cc r n (fun z => exp (k*z)*K z x*A z (remLog θ S x-v)*Q z (remLog θ T x-v)) =
        c*((∏ i,(x i)^(t i):ℝ):ℂ)*((remLog θ S x-v:ℝ):ℂ)^m*((remLog θ T x-v:ℝ):ℂ)^j) :
    localCoefficient θ S T b A Q K r n k =
      c*(budgetCell θ S T (fun i => b i+1+t i) m j:ℝ) := by
  exact field_monomial θ S T b t _ c m j hc
end FortyBoxGram.Physical
end
