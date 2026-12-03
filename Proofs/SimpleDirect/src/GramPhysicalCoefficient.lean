/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramCompactIntegral

open MeasureTheory Filter Topology Complex BHB.MTP
open scoped BigOperators Nat Real
open Classical
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

theorem field_joint {d : ℕ} (θ : ℝ) (s t : Finset (Fin d)) (b : Fin d → ℕ)
    (A Q : ℂ → ℝ → ℂ) (K : ℂ → (Fin d → ℝ) → ℂ)
    (hA : Continuous (Function.uncurry A)) (hQ : Continuous (Function.uncurry Q))
    (hK : Continuous (Function.uncurry K)) :
    Continuous (fun p : (Fin d → ℝ) × ℂ => primeIntegrand θ s t b (A p.2) (Q p.2) (K p.2) p.1) := by
  have hr (S : Finset (Fin d)) : Continuous (remLog θ S) := by unfold remLog; fun_prop
  unfold primeIntegrand
  refine Continuous.mul (Continuous.mul (by fun_prop) (hK.comp (continuous_snd.prodMk continuous_fst))) ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun (p : (Fin d → ℝ) × ℂ) v => A p.2 (remLog θ s p.1-v)*Q p.2 (remLog θ t p.1-v))
  · exact (hA.comp ((continuous_snd.comp continuous_fst).prodMk
      (((hr s).comp (continuous_fst.comp continuous_fst)).sub continuous_snd))).mul
      (hQ.comp ((continuous_snd.comp continuous_fst).prodMk
      (((hr t).comp (continuous_fst.comp continuous_fst)).sub continuous_snd)))
  · exact continuous_const.max (((hr s).comp continuous_fst).min ((hr t).comp continuous_fst))

/-- Directional Cauchy extraction through both physical integrations.
The simplex bounds inside the continuous integral are independent of the
shift and retain the simultaneous left/right cutoff exactly. -/
theorem cell_coefficient {d : ℕ} (θ : ℝ) (s t : Finset (Fin d)) (b : Fin d → ℕ)
    (A Q : ℂ → ℝ → ℂ) (K : ℂ → (Fin d → ℝ) → ℂ)
    (hA : Continuous (Function.uncurry A)) (hQ : Continuous (Function.uncurry Q))
    (hK : Continuous (Function.uncurry K)) {r : ℝ} (hr : 0<r) (n : ℕ) (k : ℂ) :
    cc r n (fun z => exp (k*z)*∫ x in cube d θ, primeIntegrand θ s t b (A z) (Q z) (K z) x) =
      ∫ x in cube d θ, ((∏ i,(max 0 (x i))^(b i+1):ℝ):ℂ)*
        (∫ v in (0:ℝ)..max 0 (min (remLog θ s x) (remLog θ t x)),
        cc r n (fun z => exp (k*z)*K z x*A z (remLog θ s x-v)*Q z (remLog θ t x-v))) := by
  let F := fun x z => exp (k*z)*primeIntegrand θ s t b (A z) (Q z) (K z) x
  have h (z : ℂ) : exp (k*z)*(∫ x in cube d θ, primeIntegrand θ s t b (A z) (Q z) (K z) x)=∫ x in cube d θ,F x z := by
    unfold F; rw [integral_const_mul]
  simp only [h]
  rw [cc_cube θ hr n F (Continuous.continuousOn ((by fun_prop : Continuous fun p : (Fin d → ℝ) × ℂ => exp (k*p.2)).mul
    (field_joint θ s t b A Q K hA hQ hK)))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  let R := remLog θ s x
  let S := remLog θ t x
  let W := ((∏ i,(max 0 (x i))^(b i+1):ℝ):ℂ)
  let V := max 0 (min R S)
  let B := fun (v : ℝ) (z : ℂ) => exp (k*z)*K z x*A z (R-v)*Q z (S-v)
  have hb (z : ℂ) : F x z=W*(∫ v in (0:ℝ)..V,B v z) := by
    unfold F primeIntegrand
    have H (v : ℝ) : B v z=(exp (k*z)*K z x)*(A z (R-v)*Q z (S-v)) := by dsimp only [B]; ring
    simp_rw [H,intervalIntegral.integral_const_mul]
    change _=W*((exp (k*z)*K z x)*(∫ v in (0:ℝ)..V,A z (R-v)*Q z (S-v)))
    dsimp only [W,R,S,V]; ring
  change cc r n (F x)=W*(∫ v in (0:ℝ)..V,cc r n (B v))
  rw [show F x = (fun z => W*(∫ v in (0:ℝ)..V,B v z)) from funext hb,cc_const_mul]
  apply congrArg (fun c : ℂ => W*c)
  apply SQ.cc_intervalIntegral hr n (le_max_left _ _)
  have h1 : Continuous (fun p : ℝ × ℂ => K p.2 x) := hK.comp (continuous_snd.prodMk continuous_const)
  have h2 : Continuous (fun p : ℝ × ℂ => A p.2 (R-p.1)) := hA.comp (continuous_snd.prodMk (continuous_const.sub continuous_fst))
  have h3 : Continuous (fun p : ℝ × ℂ => Q p.2 (S-p.1)) := hQ.comp (continuous_snd.prodMk (continuous_const.sub continuous_fst))
  exact ((((by fun_prop : Continuous (fun p : ℝ × ℂ => exp (k*p.2))).mul h1).mul h2).mul h3).continuousOn
end FortyBoxGram.Physical
end
