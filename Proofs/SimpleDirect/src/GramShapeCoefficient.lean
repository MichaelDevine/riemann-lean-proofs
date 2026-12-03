/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPhysicalCoefficient
import GramCauchyFactors
open MeasureTheory Filter Topology Complex BHB.MTP
open scoped BigOperators Nat Real
open Classical
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def localCoefficient {d : ℕ} (θ : ℝ) (S T : Finset (Fin d)) (b : Fin d → ℕ)
    (A Q : ℂ → ℝ → ℂ) (K : ℂ → (Fin d → ℝ) → ℂ)
    (r : ℝ) (n : ℕ) (k : ℂ) : ℂ :=
  ∫ x in cube d θ, ((∏ i,(max 0 (x i))^(b i+1):ℝ):ℂ)*
    (∫ v in (0:ℝ)..max 0 (min (remLog θ S x) (remLog θ T x)),
     cc r n (fun z => exp (k*z)*K z x*A z (remLog θ S x-v)*Q z (remLog θ T x-v)))

def maskCoefficient (l r : Label) (θ : ℝ) (A Q : ℂ → ℝ → ℂ)
    (K : ℂ → PrimeRole → ℝ → ℂ) (τ : ℝ) (n : ℕ) (k : ℂ) :=
  ∑ t : LabelPattern l r, ∑ E : Finset (Fin (Pattern.Dim t)),
    localCoefficient θ (E∪Pattern.leftSet t) (E∪Pattern.rightSet t) (labelDegree l r t) A Q
      (fun z x => ∏ i,K z (slotRole E (Pattern.leftSet t) (Pattern.rightSet t) i) (x i)) τ n k

private theorem cell_cont {d : ℕ} (θ : ℝ) (S T : Finset (Fin d)) (b : Fin d → ℕ)
    (A Q : ℂ → ℝ → ℂ) (K : ℂ → (Fin d → ℝ) → ℂ)
    (hA : Continuous (Function.uncurry A)) (hQ : Continuous (Function.uncurry Q))
    (hK : Continuous (Function.uncurry K)) (k : ℂ) :
    Continuous (fun z : ℂ => exp (k*z)*∫ x in cube d θ,primeIntegrand θ S T b (A z) (Q z) (K z) x) := by
  refine (by fun_prop : Continuous (fun z : ℂ => exp (k*z))).mul ?_
  let f := fun (z : ℂ) (x : Fin d → ℝ) => primeIntegrand θ S T b (A z) (Q z) (K z) x
  have hf : Continuous (Function.uncurry f) := by
    have hp : Continuous (fun p : ℂ × (Fin d → ℝ) => (p.2,p.1)) := continuous_snd.prodMk continuous_fst
    let f' := fun p : (Fin d → ℝ) × ℂ => primeIntegrand θ S T b (A p.2) (Q p.2) (K p.2) p.1
    have hj : Continuous f' := field_joint θ S T b A Q K hA hQ hK
    change Continuous (f' ∘ (fun p : ℂ × (Fin d → ℝ) => (p.2,p.1)))
    exact hj.comp hp
  exact continuous_parametric_integral_of_continuous (μ:=volume) hf (show IsCompact (cube d θ) from isCompact_Icc)

theorem mask_coefficient (l r : Label) (θ : ℝ) (A Q : ℂ → ℝ → ℂ) (K : ℂ → PrimeRole → ℝ → ℂ)
    (hA : Continuous (Function.uncurry A)) (hQ : Continuous (Function.uncurry Q))
    (hK : ∀ i, Continuous (Function.uncurry fun z => K z i)) {τ : ℝ} (hτ : 0<τ) (n : ℕ) (k : ℂ) :
    cc τ n (fun z => exp (k*z)*maskC l r θ (A z) (Q z) (K z)) = maskCoefficient l r θ A Q K τ n k := by
  have hc {G : ℂ → ℝ → ℂ} (h : Continuous (Function.uncurry G)) (z : ℂ) : Continuous (G z) :=
    h.comp (continuous_const.prodMk continuous_id)
  have P (z : ℂ) := mask_cube l r θ (A z) (Q z) (K z) (hc hA z) (hc hQ z) (fun i => hc (hK i) z)
  let V := fun (t : LabelPattern l r) (E : Finset (Fin (Pattern.Dim t))) (z : ℂ) (x : Fin (Pattern.Dim t) → ℝ) =>
    ∏ i,K z (slotRole E (Pattern.leftSet t) (Pattern.rightSet t) i) (x i)
  have hv (t : LabelPattern l r) (E : Finset (Fin (Pattern.Dim t))) : Continuous (Function.uncurry (V t E)) := by
    exact continuous_finsetProd _ fun i _ => (hK _).comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  let F := fun (t : LabelPattern l r) (E : Finset (Fin (Pattern.Dim t))) z =>
    exp (k*z)*∫ x in cube (Pattern.Dim t) θ, primeIntegrand θ (E∪Pattern.leftSet t) (E∪Pattern.rightSet t)
      (labelDegree l r t) (A z) (Q z) (V t E z) x
  have hF (t : LabelPattern l r) (E : Finset (Fin (Pattern.Dim t))) : Continuous (F t E) := by
    exact cell_cont θ (E∪Pattern.leftSet t) (E∪Pattern.rightSet t) (labelDegree l r t) A Q (V t E) hA hQ (hv t E) k
  have split (z : ℂ) : exp (k*z)*maskC l r θ (A z) (Q z) (K z)=∑ t : LabelPattern l r,
      ∑ E : Finset (Fin (Pattern.Dim t)),F t E z := by
    rw [P]; simp only [cubeMask,Finset.mul_sum,F,V]
  simp only [split,maskCoefficient]
  rw [cc_finset_sum hτ n _ (fun t _ => (continuous_finsetSum _ fun E _ => hF t E).continuousOn)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [cc_finset_sum hτ n _ (fun E _ => (hF t E).continuousOn)]
  exact Finset.sum_congr rfl fun E _ => cell_coefficient _ _ _ _ A Q _ hA hQ (hv t E) hτ n k

theorem i_ray_coeff (l r : Label) (i j : ℕ) (θ : ℝ) (a b c k : ℂ) {τ : ℝ} (hτ : 0<τ) (n : ℕ) :
    cc τ n (fun z => exp (k*z)*Ishape l r i j θ (a*z) (b*z) (c*z)) =
      maskCoefficient l r θ (fun z => leftI i θ (b*z)) (fun z => rightI j θ (a*z) (c*z))
      (fun z => iPulse (a*z) (b*z) (c*z)) τ n k := by
  apply mask_coefficient l r θ
  · unfold Function.uncurry leftI derivMon valMon; fun_prop
  · unfold Function.uncurry rightI derivMon valMon primMon; fun_prop
  · intro role; cases role <;> unfold Function.uncurry iPulse localLimit <;> fun_prop
  · exact hτ

theorem j_ray_coeff (l r : Label) (i j : ℕ) (θ : ℝ) (a b k : ℂ) {τ : ℝ} (hτ : 0<τ) (n : ℕ) :
    cc τ n (fun z => exp (k*z)*Jshape l r i j θ (a*z) (b*z)) =
      maskCoefficient l r θ (fun z => leftI i θ (a*z)) (fun z => leftI j θ (b*z))
      (fun z => jPulse (a*z) (b*z)) τ n k := by
  apply mask_coefficient l r θ
  · unfold Function.uncurry leftI derivMon valMon; fun_prop
  · unfold Function.uncurry leftI derivMon valMon; fun_prop
  · intro role; cases role <;> unfold Function.uncurry jPulse localLimit <;> fun_prop
  · exact hτ
end FortyBoxGram.Physical
end
