/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The physical selected Gram and the unmarked high polynomial by all
   selected detector rows require one scalar residue/table identification. -/
import ProjectionMomentRows
import GramDetectorMoment
import ClippedHighGram

set_option maxRecDepth 8192
noncomputable section
open Polynomial Distinct67
open scoped BigOperators
namespace FortyBoxProjection
open FortyBoxPhysicalWords FortyBoxMarked FortyBoxMarked.Mixed FortyBoxGram.Physical
open FortyBoxClipped FortyBoxSpline

structure NativeGramAgreement : Prop where
  selected (i j : M40FullTable.J) :
    continuumValue (readMark (M40FullTable.label i).1) (readMark (M40FullTable.label j).1)
      ((M40FullTable.label i).2-1) ((M40FullTable.label j).2-1) (M40Mixed.θ:ℝ) (1/200) = Gtab i j
  monomial (r : Array ℕ×ℕ) (hr : r∈M40Witness.allDetectors.toList) (hne : r.1.isEmpty=false) (i : ℕ) :
    continuumValue .empty (readMark r.1.toList) i (r.2-1) (M40Mixed.θ:ℝ) (1/200) =
      (FortyBoxGram.gram [] (i+1) r.1.toList r.2 M40Mixed.θ:ℝ)

theorem gram_join (rh : RiemannHypothesis) (wt : BHB.Weight)
    (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r) (i j : ℕ) {g : ℝ}
    (e : continuumValue l r i j (M40Mixed.θ:ℝ) (1/200)=g) :
    MomentLimit wt.toHeightWeight
      (dot (physicalDetector l (X^(i+1)) (M40Mixed.θ:ℝ)) (physicalDetector r (X^(j+1)) (M40Mixed.θ:ℝ))) g := by
  rw [← e]
  exact physical_detector_gram rh l r hl hr i j wt (by norm_num [M40Mixed.θ,M40Ordinary.psi])
    (by norm_num [M40Mixed.θ,M40Ordinary.psi]) (by norm_num) (by norm_num [M40Mixed.θ,M40Ordinary.psi])

theorem selected_gram (rh : RiemannHypothesis) (wt : BHB.Weight) (ag : NativeGramAgreement)
    (i j : M40FullTable.J) : MomentLimit wt.toHeightWeight (dot (D i) (D j)) (Gtab i j) := by
  have hi:=rows_valid i
  have hj:=rows_valid j
  obtain ⟨ei,li⟩:=read_valid _ hi.1
  obtain ⟨ej,lj⟩:=read_valid _ hj.1
  have H:=gram_join rh wt _ _ li lj ((M40FullTable.label i).2-1) ((M40FullTable.label j).2-1) (ag.selected i j)
  change MomentLimit wt.toHeightWeight (dot (physicalDetector _ _ _) (physicalDetector _ _ _)) (M40FullTable.G i j:ℝ)
  simpa only [Gtab,Nat.sub_add_cancel hi.2,Nat.sub_add_cancel hj.2] using H

def entry (j : M40FullTable.J) : Array ℕ×ℕ := M40Witness.allDetectors[j.val]?.getD (#[],0)

theorem entry_mem (j : M40FullTable.J) : entry j∈M40Witness.allDetectors.toList := by
  have hs : M40Witness.allDetectors.size=218 := by decide +kernel
  have hj : j.val<M40Witness.allDetectors.size := hs.symm ▸ j.isLt
  simp only [entry,Array.getElem?_eq_getElem hj,Option.getD_some]
  simp

theorem entry_good : ∀ j : M40FullTable.J, validMark (entry j).1.toList=true ∧ 0<(entry j).2 := by decide +kernel

theorem entry_degree : ∀ j : M40FullTable.J, (entry j).1.isEmpty=true → (entry j).2≤23 := by decide +kernel

def upper (P : ℝ[X]) : Field := detector P (M40Mixed.θ:ℝ)

theorem scaled_annihilate {L : Slope→L[ℝ]ℝ}
    (h : ∀ d∈M40Clipped.directions,L (residualSlope d)=0) (w : M40Ordinary.Word) :
    L (scaledSlope w)=0 := by
  rw [apply_scaled]
  have hs : (M40Clipped.directions.map (fun d=>(M40Clipped.coeff w d:ℝ)*L (residualSlope d))).sum=0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hx
    rw [h d hd,mul_zero]
  rw [hs,mul_zero]

def rowDetector (r : Array ℕ×ℕ) : Field :=
  physicalDetector (readMark r.1.toList) (X^r.2) (M40Mixed.θ:ℝ)

theorem row_of_entry (rh : RiemannHypothesis) (wt : BHB.Weight) (ag : NativeGramAgreement)
    (r : Array ℕ×ℕ) (hr : r∈M40Witness.allDetectors.toList) (hv : validMark r.1.toList=true)
    (hp : 0<r.2) (hdegree : r.1.isEmpty=true → r.2≤23) :
    ∃ L : Slope→L[ℝ]ℝ, (∀ v : M40Ordinary.Word, L (scaledSlope v)=0) ∧
    ∀ P : ℝ[X], P.eval 0=0 → (∀ k : ℕ,k<23 → against (legSlope k) (taperGradient P)=0) →
      MomentLimit wt.toHeightWeight (dot (upper P) (rowDetector r)) (L (taperGradient P)) := by
  have hn : r.2-1+1=r.2 := by omega
  obtain ⟨e,hl⟩:=read_valid r.1.toList hv
  by_cases he : r.1.isEmpty=false
  · have H (n : ℕ) := gram_join rh wt .empty _ (fun i=>Fin.elim0 i) hl n (r.2-1) (ag.monomial r hr he n)
    have hc (n : ℕ) : MomentLimit wt.toHeightWeight (fun T z => (detector (X^(n+1)) (M40Mixed.θ:ℝ) T z*
        star (rowDetector r T z)).re) (FortyBoxGram.gram [] (n+1) r.1.toList r.2 M40Mixed.θ:ℝ) := by
      have K:=H n
      rw [hn] at K
      unfold dot at K
      simpa only [empty_detector,listOfLabel,rowDetector] using K
    obtain ⟨L,hL,hP⟩:=polynomial_marked wt.toHeightWeight (rowDetector r) r hr he M40Mixed.θ hc
    exact ⟨L,scaled_annihilate hL,fun P hp _=>hP P hp⟩
  · have hb : r.1.isEmpty=true := Bool.eq_true_of_not_eq_false he
    have emp : r.1.toList=[] := by simpa using hb
    let m := r.2-1
    let R : ℝ[X] := X^(m+1)
    have hm : m<23 := by have hh : r.2≤23 := hdegree hb; dsimp only [m]; omega
    have DR : rowDetector r=upper R := by
      funext T z
      simp only [rowDetector,emp,readMark,empty_detector,upper,R,m,hn]
    let L : Slope→L[ℝ]ℝ := (6*(M40Ordinary.psi:ℝ))⁻¹ • against (taperGradient R)
    refine ⟨L,scaled_annihilate (fun d hd=>?_),?_⟩
    · have bound : M40Clipped.directions.all (fun b=>decide (b.1≤20))=true := by decide +kernel
      have hd1 := of_decide_eq_true (List.all_eq_true.mp bound d hd)
      change (6*(M40Ordinary.psi:ℝ))⁻¹*(against (taperGradient R) (residualSlope d))=0
      rw [show taperGradient R = ((m:ℝ)+1) • restrictUnit (fun x=>x^m) (continuous_id.pow m) from gradient_monomial m]
      change _*(against (((m:ℝ)+1) • restrictUnit (fun x=>x^m) _) (residualSlope d))=0
      have eq : against (((m:ℝ)+1) • restrictUnit (fun x=>x^m) (continuous_id.pow m)) (residualSlope d) =
        ((m:ℝ)+1)*against (restrictUnit (fun x=>x^m) (continuous_id.pow m)) (residualSlope d) := by
        rw [against_comm,map_smul,against_comm (residualSlope d)]; rfl
      rw [eq,residualSlope,against_restrict,remnant_monomial_zero _ _ hd1 _ hm,mul_zero,mul_zero]
    · intro P hP hhigh
      rw [DR]
      have H:=native_high_gram rh wt P R hP (by simp [R]) hhigh
      unfold dot upper
      simpa only [L,ContinuousLinearMap.smul_apply,smul_eq_mul,div_eq_inv_mul] using H

theorem entry_row (rh : RiemannHypothesis) (wt : BHB.Weight) (ag : NativeGramAgreement) (j : M40FullTable.J) :
    ∃ L : Slope→L[ℝ]ℝ, (∀ v : M40Ordinary.Word, L (scaledSlope v)=0) ∧
    ∀ P : ℝ[X], P.eval 0=0 → (∀ k : ℕ,k<23 → against (legSlope k) (taperGradient P)=0) →
      MomentLimit wt.toHeightWeight (dot (upper P) (D j)) (L (taperGradient P)) := by
  have e : M40FullTable.label j = ((entry j).1.toList,(entry j).2) := by unfold entry M40FullTable.label; rfl
  have eD : D j=rowDetector (entry j) := by
    funext T z
    unfold D selectedDetector rowDetector
    rw [e]
  rw [eD]
  exact row_of_entry rh wt ag (entry j) (entry_mem j) (entry_good j).1 (entry_good j).2 (entry_degree j)

#print axioms selected_gram
#print axioms entry_row
end FortyBoxProjection
end
