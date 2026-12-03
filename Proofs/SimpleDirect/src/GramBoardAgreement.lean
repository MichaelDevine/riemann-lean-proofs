/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramNativeNodeLists
import ProjectionGramLink
open Polynomial Distinct67
open scoped BigOperators
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked FortyBoxGram.Series

/-- The marked zero-average covariance has the exact rational native
Heap–Li–Zhao entry, for every pair of the physical monomial detectors. -/
theorem continuum_native (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) (wt : BHB.Weight) {θ : ℚ} (hθ : 0<θ) (ht : θ<1/2) :
    continuumValue l r i j (θ:ℝ) (1/200)=
    (FortyBoxGram.gram (Mixed.listOfLabel l) (i+1) (Mixed.listOfLabel r) (j+1) θ:ℝ) := by
  rw [continuum_rational rh l r hl hr i j wt hθ ht,rational_native l r hl hr]

theorem physical_native_gram (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) (wt : BHB.Weight) {θ : ℚ} (hθ : 0<θ) (ht : θ<1/2) :
    MomentLimit wt.toHeightWeight (fun T z =>
      (Mixed.physicalDetector l (X^(i+1)) θ T z*star (Mixed.physicalDetector r (X^(j+1)) θ T z)).re)
      (FortyBoxGram.gram (Mixed.listOfLabel l) (i+1) (Mixed.listOfLabel r) (j+1) θ:ℝ) := by
  rw [←rational_native l r hl hr i j θ]
  exact physical_rational rh l r hl hr i j wt hθ ht
end FortyBoxGram.Physical

namespace FortyBoxProjection
open FortyBoxPhysicalWords FortyBoxMarked FortyBoxMarked.Mixed FortyBoxGram.Physical

private theorem rows_array_valid :
    ∀ r∈M40Witness.allDetectors.toList,validMark r.1.toList=true ∧ 0<r.2 := by decide +kernel

/-- Both required parts of the physical projection's scalar Gram
interface follow under RH at the selected rational native length. -/
theorem native_gram_agreement (rh : RiemannHypothesis) (wt : BHB.Weight) : NativeGramAgreement := by
  have hθ : (0:ℚ)<M40Mixed.θ := by norm_num [M40Mixed.θ,M40Ordinary.psi]
  have hsmall : M40Mixed.θ<1/2 := by norm_num [M40Mixed.θ,M40Ordinary.psi]
  constructor
  · intro i j
    have hi:=rows_valid i
    have hj:=rows_valid j
    obtain ⟨ei,li⟩:=read_valid _ hi.1
    obtain ⟨ej,lj⟩:=read_valid _ hj.1
    have H:=continuum_native rh _ _ li lj ((M40FullTable.label i).2-1) ((M40FullTable.label j).2-1) wt hθ hsmall
    simpa only [ei,ej,Nat.sub_add_cancel hi.2,Nat.sub_add_cancel hj.2,Gtab,M40FullTable.G] using H
  · intro r hr _ i
    obtain ⟨e,h⟩:=read_valid r.1.toList (rows_array_valid r hr).1
    have H:=continuum_native rh .empty _ (fun i=>Fin.elim0 i) h i (r.2-1) wt hθ hsmall
    rw [show listOfLabel .empty=[] from rfl,e,Nat.sub_add_cancel (rows_array_valid r hr).2] at H
    exact H
#print axioms native_gram_agreement
end FortyBoxProjection
end
