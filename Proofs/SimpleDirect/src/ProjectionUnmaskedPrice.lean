/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Unmasked smooth price of the selected projected, negative, diagonal-cost
   and repeat-window matrix terms on genuine prime words. -/
import ProjectionSelectedWitness
noncomputable section
open Distinct67
open scoped BigOperators Matrix
namespace FortyBoxProjection
open M40FullTable

def weightedWords (p : N→ℚ) := lin (fun i=>(p i:ℝ)) W
def energy (X : Field) (T : ℝ) (z : ℂ) := ‖X T z‖^2
def matrixField (B : WMat) (T : ℝ) (z : ℂ) := ∑ i,∑ j,(B i j:ℝ)*dot (W i) (W j) T z
def diagonalField (d : N→ℚ) (T : ℝ) (z : ℂ) := ∑ i,(d i:ℝ)*energy (W i) T z

theorem energy_eq (X : Field) : energy X=dot X X := by
  funext T z; simp [energy,dot,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]

theorem negative_mean (rh : RiemannHypothesis) (wt : TMA.HeightWeight) (v : N→ℚ) :
    MomentLimit wt (energy (weightedWords v)) (qform O v:ℝ) := by
  rw [energy_eq]
  have h:=word_word rh wt (fun i=>(v i:ℝ)) (fun i=>(v i:ℝ))
  rw [show form (fun i=>(v i:ℝ)) Otab (fun i=>(v i:ℝ))=(qform O v:ℝ) from cast_form v O v] at h
  exact h

theorem matrix_mean (rh : RiemannHypothesis) (wt : TMA.HeightWeight) (B : WMat) :
    MomentLimit wt (matrixField B) (∑ i,∑ j,(B i j:ℝ)*(O i j:ℝ)) :=
  MomentLimit.sum Finset.univ fun i _=>MomentLimit.sum Finset.univ fun j _=>
    (FortyBoxPhysicalWords.selected_ordinary_RH rh wt i j).const_mul (B i j:ℝ)

theorem diagonal_mean (rh : RiemannHypothesis) (wt : TMA.HeightWeight) (d : N→ℚ) :
    MomentLimit wt (diagonalField d) (∑ i,(d i:ℝ)*(O i i:ℝ)) := by
  unfold diagonalField
  simp_rw [energy_eq]
  exact MomentLimit.sum Finset.univ fun i _=>
    (FortyBoxPhysicalWords.selected_ordinary_RH rh wt i i).const_mul (d i:ℝ)

def price {I J : Type*} [Fintype I] [Fintype J] (p : I→N→ℚ) (n : J→N→ℚ) (d : N→ℚ) (B : WMat) : ℝ :=
  (∑ i,(qform H (p i):ℝ))-(∑ j,(qform O (n j):ℝ))-(∑ i,(d i:ℝ)*(O i i:ℝ))-
    ∑ i,∑ j,(B i j:ℝ)*(O i j:ℝ)

def observed {I J : Type*} [Fintype I] [Fintype J] (p : I→N→ℚ) (n : J→N→ℚ) (d : N→ℚ) (B : WMat)
    (A : I→Field) (T : ℝ) (z : ℂ) :=
  (∑ i,reward (weightedWords (p i)) (A i) T z)-(∑ j,energy (weightedWords (n j)) T z)-
    diagonalField d T z-matrixField B T z

theorem unmasked {I L : Type*} [Fintype I] [Fintype L] (rh : RiemannHypothesis) (wt : BHB.Weight)
    (ag : NativeGramAgreement) (p : I→N→ℚ) (n : L→N→ℚ) (d : N→ℚ) (B : WMat)
    {target : ℝ} (margin : target<price p n d B) :
    ∃ A : I→Field, (∀ i T (z : Zeta23.zetaZeroConfig.carrier), Zeta23.zeroMult z≠1 → A i T z=0) ∧
      ∃ c : ℝ, target<c ∧ MomentLimit wt.toHeightWeight (observed p n d B A) c := by
  let neg : ℝ := ∑ j,(qform O (n j):ℝ)
  let diag : ℝ := ∑ i,(d i:ℝ)*(O i i:ℝ)
  let rep : ℝ := ∑ i,∑ j,(B i j:ℝ)*(O i j:ℝ)
  have h : target+rep+diag+neg < ∑ i,(qform H (p i):ℝ) := by
    change target < _-neg-diag-rep at margin; linarith only [margin]
  obtain ⟨A,hs,c,hc,hm⟩:=selected_projection rh wt ag p h
  have e:=(((hm.add ((MomentLimit.sum Finset.univ (fun j _=>negative_mean rh wt.toHeightWeight (n j))).const_mul (-1))).add
    ((diagonal_mean rh wt.toHeightWeight d).const_mul (-1))).add ((matrix_mean rh wt.toHeightWeight B).const_mul (-1)))
  refine ⟨A,hs,c-neg-diag-rep,by linarith only [hc],?_⟩
  convert e.congr (g:=observed p n d B A) (fun T z=>?_) using 1
  · change c-neg-diag-rep=c+ -1*neg+ -1*diag+ -1*rep
    ring
  · unfold observed weightedWords
    ring

#print axioms unmasked
end FortyBoxProjection
end
