/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The exact 95-direction clipped contraction and its fixed polynomial
   approximants for any real signed row of physical prime words. -/
import ProjectionMomentRows
import MixedClippedActualWords
import ClippedBernstein
import ClippedHighGram

set_option maxHeartbeats 60000
noncomputable section
open Distinct67 Polynomial Filter Topology
open scoped BigOperators
namespace FortyBoxProjection
open FortyBoxPhysicalWords FortyBoxClipped FortyBoxSpline

def sumSlope {I : Type*} [Fintype I] (p : I→ℝ) (U : I→Slope) : Slope := ∑ i,p i • U i
def sumFunctional {I : Type*} [Fintype I] (p : I→ℝ) (V : I→Slope→L[ℝ]ℝ) : Slope→L[ℝ]ℝ := ∑ i,p i • V i
def wordSlopes {I : Type*} [Fintype I] (w : I→M40Ordinary.Word) (p : I→ℝ) := sumSlope p (fun i=>scaledSlope (w i))
def wordResponseRow {I : Type*} [Fintype I] (w : I→M40Ordinary.Word) (p : I→ℝ) := sumFunctional p (fun i=>wordFunctional (w i))
def clipRow {I : Type*} (w : I→M40Ordinary.Word) (i j : I) := (M40Clipped.clippedEntry (w i) (w j):ℝ)

abbrev targetSlope := wordSlopes M40FullTable.word
abbrev response := wordResponseRow M40FullTable.word
abbrev Clip := clipRow M40FullTable.word

theorem target_fixed (p : M40FullTable.N→ℝ) : eraseLow (targetSlope p)=targetSlope p := by
  apply eraseLow_fixed; intro k hk
  have h (i : M40FullTable.N) : against (legSlope k) (scaledSlope (M40FullTable.word i))=0 := by
    have H:=eraseLow_orthogonal (scaledSlope (M40FullTable.word i)) k hk
    rwa [scaled_fixed] at H
  simp only [targetSlope,wordSlopes,sumSlope,map_sum,map_smul,smul_eq_mul,h,mul_zero,Finset.sum_const_zero]

theorem linear_contract {I J : Type*} [Fintype I] [Fintype J] (p : I→ℝ) (q : J→ℝ)
    (U : I→Slope) (V : J→Slope→L[ℝ]ℝ) (K : I→J→ℝ) (h : ∀ i j, V j (U i)=K i j) :
    sumFunctional q V (sumSlope p U) = form p K q := by
  unfold sumFunctional sumSlope
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,h,form,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem word_contract {I : Type*} [Fintype I] (w : I→M40Ordinary.Word) (p q : I→ℝ) :
    wordResponseRow w q (wordSlopes w p) = form p (clipRow w) q := by
  exact linear_contract p q (fun i=>scaledSlope (w i)) (fun j=>wordFunctional (w j))
    (clipRow w) (fun i j=>scaled_mixed (w i) (w j))

abbrev form_mixed := word_contract M40FullTable.word

theorem slope_gram (p q : M40FullTable.N→ℝ) :
    against (targetSlope q) (targetSlope p) = (6*(M40Ordinary.psi:ℝ))*form p Clip q := by
  have e (i : M40FullTable.N) : against (targetSlope q) (scaledSlope (M40FullTable.word i)) =
      ∑ j,q j*((6*(M40Ordinary.psi:ℝ))*Clip i j) := by
    rw [against_comm]
    simp only [targetSlope,wordSlopes,sumSlope,map_sum,map_smul,smul_eq_mul,scaled_gram,Clip,clipRow,M40FullTable.clipped]
  rw [show against (targetSlope q) (targetSlope p)=∑ i,p i*against (targetSlope q) (scaledSlope (M40FullTable.word i)) by
    simp only [targetSlope,wordSlopes,sumSlope,map_sum,map_smul,smul_eq_mul]]
  simp only [e,form,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def primitive (q : ℝ[X]) := Classical.choose (primitive_ok q)
theorem primitive_gradient (q : ℝ[X]) : taperGradient (primitive q)=q.toContinuousMapOn Interval := by
  change (primitive q).derivative.toContinuousMapOn Interval = _
  unfold primitive; rw [(Classical.choose_spec (primitive_ok q)).1]
theorem primitive_zero (q : ℝ[X]) : (primitive q).eval 0=0 := (Classical.choose_spec (primitive_ok q)).2

def trialP (N : ℕ) (p : M40FullTable.N→ℝ) := primitive (highBernstein N (targetSlope p))
theorem trial_zero (N : ℕ) (p : M40FullTable.N→ℝ) : (trialP N p).eval 0=0 := primitive_zero _
theorem trial_high (N : ℕ) (p : M40FullTable.N→ℝ) (j : ℕ) (hj : j<23) :
    against (legSlope j) (taperGradient (trialP N p))=0 := by
  rw [trialP,primitive_gradient]; exact highBernstein_orthogonal _ _ _ hj
theorem trial_limit (p : M40FullTable.N→ℝ) :
    Tendsto (fun N : ℕ=>taperGradient (trialP N p)) atTop (𝓝 (targetSlope p)) := by
  simp only [trialP,primitive_gradient]
  exact highBernstein_tendsto _ (target_fixed p)

theorem right_response (rh : RiemannHypothesis) (wt : BHB.Weight) (P : ℝ[X]) (hp : P.eval 0=0)
    (p : M40FullTable.N→ℝ) :
    MomentLimit wt.toHeightWeight (dot (detector P (M40Mixed.θ:ℝ)) (lin p W)) (response p (taperGradient P)) := by
  rw [dot_symm]
  simp only [response,wordResponseRow,sumFunctional,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  apply left_lin
  intro i
  rw [dot_symm]
  exact native_polynomial_word rh wt _ (selected_word i) P hp

#print axioms slope_gram
#print axioms trial_limit
end FortyBoxProjection
end
