/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Selected positive factors tested against actual simple-supported
   detectors with the rational native inverse and the 95 clipped channels. -/
import ProjectionPhysicalTrial
import ProjectionRationalInverse
noncomputable section
open Distinct67
open scoped BigOperators Matrix
namespace FortyBoxProjection
open M40FullTable

def dual (p : N→ℚ) : J→ℚ := G⁻¹ *ᵥ (C *ᵥ p)

theorem selected_price (p : N→ℚ) :
    stationary (fun i => (p i:ℝ)) (fun j=>(dual p j:ℝ)) = (qform H p:ℝ) := by
  unfold stationary
  change 2*form _ (fun i j=>(C i j:ℝ)) _-form _ (fun i j=>(G i j:ℝ)) _+
    form _ (fun i j=>(clipped i j:ℝ)) _ = _
  rw [cast_form,cast_form,cast_form]
  have K:=congrArg (fun x:ℚ=>(x:ℝ)) (total_inverse_value G C clipped p)
  change _ = ((p ⬝ᵥ ((C.transpose*G⁻¹*C+clipped) *ᵥ p):ℚ):ℝ)
  simpa only [dual,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat] using K

/-- Any strict trial value below the exact native positive-factor price is
realized by one fixed Bernstein index for the entire finite positive family. -/
theorem selected_projection {I : Type*} [Fintype I] (rh : RiemannHypothesis) (wt : BHB.Weight)
    (ag : NativeGramAgreement) (p : I→N→ℚ) {target : ℝ}
    (h : target<∑ i, (qform H (p i):ℝ)) :
    ∃ B : I→Field, (∀ i T (z : Zeta23.zetaZeroConfig.carrier), Zeta23.zeroMult z≠1 → B i T z=0) ∧
      ∃ c : ℝ, target<c ∧ MomentLimit wt.toHeightWeight
        (fun T z=>∑ i,reward (lin (fun j=>(p i j:ℝ)) W) (B i) T z) c := by
  let a (i : I) := fun j=>(p i j:ℝ)
  let d (i : I) := fun j=>(dual (p i) j:ℝ)
  have h' : target < ∑ i, stationary (a i) (d i) := by simpa only [a,d,selected_price] using h
  obtain ⟨n,c,hc,hm⟩:=finite_rows rh wt ag a d h'
  exact ⟨fun i=>A (a i) (d i) n,fun i T z h=>supported _ _ _ T z h,c,hc,hm⟩

#print axioms selected_projection
end FortyBoxProjection
end
