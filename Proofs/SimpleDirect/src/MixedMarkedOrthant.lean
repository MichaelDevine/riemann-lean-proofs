/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Fubini reduction for the full marked moment's shared and free logarithms.
   The integral transport follows Knausgård's Apache-2.0 unmarked integral_Gr. -/
import MixedSharpNative
import MixedMarkedUnitTable

noncomputable section
open MeasureTheory Distinct67 Distinct67.WPD.MMAux
open scoped BigOperators
namespace FortyBoxMarked.Mixed

def freeFiber (l : Label) (P : Polynomial ℝ) (θ : ℝ) (r : ℕ) {d : ℕ} (u : Fin d → ℝ) :=
  ∫ v : Fin r → ℝ, (∏ j,ind (v j))*weightedHr l P θ u v

def markedKernel (l : Label) (P : Polynomial ℝ) (θ : ℝ) {d : ℕ} (u : Fin d → ℝ) :=
  ∑ r ∈ Finset.range 3, (r.factorial:ℝ)⁻¹*freeFiber l P θ r u

theorem integral_fiber (l : Label) {P : Polynomial ℝ} (hP : P.eval 0=0) {θ : ℝ}
    (hθ : 0<θ) {d : ℕ} {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) (r : ℕ) :
    Integrable (fun u : Fin d → ℝ => K u * freeFiber l P θ r u) ∧
    (∫ x in Set.Ici (0:Fin (d+r) → ℝ),weightedGr l P θ K r x) =
      ∫ u : Fin d → ℝ, K u*freeFiber l P θ r u := by
  have hG := markedRegular l hP hθ hK r
  obtain ⟨h1,h2⟩ := integral_append (integrable_of_fnRegular hG)
  have he : (fun u : Fin d → ℝ => ∫ v : Fin r → ℝ, weightedGr l P θ K r (Fin.append u v)) =
      fun u => K u*freeFiber l P θ r u := by
    funext u
    simp only [weightedGr,Fin.append_left,Fin.append_right,mul_assoc,integral_const_mul,freeFiber]
  rw [he] at h1 h2
  exact ⟨h1,(setIntegral_Ici_of_fnRegular hG).trans h2⟩

theorem labelIntegral_kernel (l : Label) {P : Polynomial ℝ} (hP : P.eval 0=0) {θ : ℝ}
    (hθ : 0<θ) {d : ℕ} {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) :
    labelIntegral l P θ d K = (d.factorial:ℝ)⁻¹ *
      ∫ u in Set.Ici (0:Fin d→ℝ), K u*markedKernel l P θ u := by
  unfold labelIntegral markedKernel
  congr 1
  have he (r : ℕ) :
    (r.factorial:ℝ)⁻¹ * (∫ x in Set.Ici (0:Fin (d+r)→ℝ),weightedGr l P θ K r x) =
      ∫ u : Fin d→ℝ, (r.factorial:ℝ)⁻¹*(K u*freeFiber l P θ r u) := by
    rw [(integral_fiber l hP hθ hK r).2,integral_const_mul]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun r _ => (integral_fiber l hP hθ hK r).1.const_mul _)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · congr 1; funext u
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl
    intro r _; ring
  · intro u hu
    have K0 : K u=0 := by
      by_contra h
      obtain ⟨R,hR⟩ := hK.supp
      exact hu (fun i=>(hR u h i).1)
    rw [K0,zero_mul]

#print axioms labelIntegral_kernel
end FortyBoxMarked.Mixed
end
