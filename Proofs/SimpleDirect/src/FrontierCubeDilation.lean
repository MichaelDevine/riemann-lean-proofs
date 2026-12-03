/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Dilation and Fubini for arbitrary finite products of actual sharp channels. -/
import FrontierLetterBV
import FrontierTranslatedPower
noncomputable section
open MeasureTheory Filter Distinct67 FrontierWords
open scoped BigOperators
namespace FrontierCubature

def scaled (ψ:ℝ) (c:ℕ) (x:ℝ) := ψ⁻¹*taper c (x/ψ)
def cells {d:ℕ} (ψ:ℝ) (c:Fin d→ℕ) (u:Fin d→ℝ) := ∏i,scaled ψ (c i) (u i)
theorem scaled_mem {ψ:ℝ} (hp:0<ψ) (c:ℕ) (x:ℝ) :
    x/ψ∈Set.Ico (left c) (right c) ↔ x∈Set.Ico (ψ*left c) (ψ*right c) := by
  simp only [Set.mem_Ico,le_div_iff₀ hp,div_lt_iff₀ hp,mul_comm (left c) ψ,mul_comm (right c) ψ]

theorem scalar_dilate {ψ:ℝ} (hp:0<ψ) (c:ℕ) (F:ℝ→ℝ) :
    (∫ x,scaled ψ c x*F x)=∫ t in left c..right c,affine c t*F (ψ*t) := by
  let I:=Set.Ico (ψ*left c) (ψ*right c)
  let G:=fun t=>affine c (t/ψ)*F t
  have repr:(fun x=>scaled ψ c x*F x)=I.indicator (fun x=>ψ⁻¹*G x):=by
    funext x;by_cases hx:x∈I
    · simp [scaled,taper,I,hx,(scaled_mem hp _ _).mpr hx,G,mul_assoc,Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx];simp [scaled,taper,Set.indicator_of_notMem (fun h=>hx ((scaled_mem hp _ _).mp h))]
  have h : left c≤right c:=by unfold left right;linarith
  rw [repr,integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left h hp.le),intervalIntegral.integral_const_mul]
  rw [←smul_eq_mul,←intervalIntegral.integral_comp_mul_left G hp.ne']
  apply intervalIntegral.integral_congr;intro t _
  simp [G,hp.ne',mul_comm ψ t]

theorem cells_integrable {d:ℕ} {ψ:ℝ} (hp:0<ψ) (c:Fin d→ℕ) {F:(Fin d→ℝ)→ℝ} (hc:Continuous F) :
    Integrable (fun u=>cells ψ c u*F u) := by
  let I: Set (Fin d→ℝ):=Set.univ.pi (fun i=>Set.Ico (ψ*left (c i)) (ψ*right (c i)))
  let G:=fun u:Fin d→ℝ=>(∏i,ψ⁻¹*affine (c i) (u i/ψ))*F u
  have cg:Continuous G:=(continuous_finsetProd _ (fun i _=>continuous_const.mul ((affine_continuous _).comp ((continuous_apply i).div_const _)))).mul hc
  have hm:MeasurableSet I:=MeasurableSet.univ_pi fun _=>measurableSet_Ico
  have incl:I⊆Set.Icc (fun i=>ψ*left (c i)) (fun i=>ψ*right (c i)):=fun u hu=>
    ⟨fun i=>(hu i (Set.mem_univ _)).1,fun i=>(hu i (Set.mem_univ _)).2.le⟩
  have H:= ((cg.continuousOn.integrableOn_Icc (μ:=volume)).mono_set incl).integrable_indicator hm
  convert H using 1
  funext u
  by_cases h:u∈I
  · rw [Set.indicator_of_mem h]
    unfold cells G;congr 1
    apply Finset.prod_congr rfl;intro i _
    simp [scaled,taper,Set.indicator_of_mem ((scaled_mem hp _ _).mpr (h i (Set.mem_univ _)))]
  · rw [Set.indicator_of_notMem h]
    have hex:∃ i,u i∉Set.Ico (ψ*left (c i)) (ψ*right (c i)):=by
      by_contra! he;exact h (fun i _=>he i)
    obtain ⟨i,hi⟩:=hex
    have z:scaled ψ (c i) (u i)=0:=by
      simp [scaled,taper,Set.indicator_of_notMem (fun hu=>hi ((scaled_mem hp _ _).mp hu))]
    rw [cells,Finset.prod_eq_zero (Finset.mem_univ i) z,zero_mul]

theorem integral_cons {d:ℕ} (F:(Fin (d+1)→ℝ)→ℝ) (hf:Integrable F):
    (∫ u,F u) = ∫ x:ℝ,∫ v:Fin d→ℝ,F (Fin.cons x v) := by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1)=>ℝ) 0
  have hm:=volume_preserving_piFinSuccAbove (fun _ : Fin (d+1)=>ℝ) 0
  have h := hm.symm.integral_comp' F
  have hi : Integrable (fun p:ℝ×(Fin d→ℝ)=>F (e.symm p)):=hm.symm.integrable_comp_of_integrable hf
  rw [←h]
  change (∫ p : ℝ×(Fin d→ℝ),F (e.symm p))=_
  rw [show (volume:Measure (ℝ×(Fin d→ℝ)))=volume.prod volume from rfl,integral_prod _ hi]
  simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_zero']

def rectangle : (d:ℕ)→(Fin d→ℕ)→((Fin d→ℝ)→ℝ)→ℝ
  | 0,_,F=>F 0
  | d+1,c,F=>∫ t in left (c 0)..right (c 0),affine (c 0) t*rectangle d (fun i=>c i.succ)
      (fun v=>F (Fin.cons t v))

theorem product_dilate {d:ℕ} {ψ:ℝ} (hp:0<ψ) (c:Fin d→ℕ) (F:(Fin d→ℝ)→ℝ) (hf:Continuous F) :
    (∫ u,cells ψ c u*F u)=rectangle d c (fun v=>F (fun i=>ψ*v i)) := by
  induction d with
  | zero=>
    simp only [cells,Fin.prod_univ_zero,one_mul,rectangle,WPD.MMAux.integral_fin0];congr 1;exact Subsingleton.elim _ _
  | succ d ih=>
    rw [integral_cons _ (cells_integrable hp c hf)]
    have val (x:ℝ) (v:Fin d→ℝ):
        cells ψ c (Fin.cons x v)*F (Fin.cons x v)=scaled ψ (c 0) x*
          (cells ψ (fun i=>c i.succ) v*F (Fin.cons x v)):=by
      unfold cells;rw [Fin.prod_univ_succ];simp [mul_assoc]
    simp_rw [val,integral_const_mul]
    rw [scalar_dilate hp]
    apply intervalIntegral.integral_congr;intro t _
    dsimp only
    congr 1
    have cont:Continuous (fun v:Fin d→ℝ=>F (Fin.cons (ψ*t) v)):=hf.comp (by fun_prop)
    rw [ih _ _ cont]
    congr 1;funext v;congr 1;funext i;refine Fin.cases ?_ (fun j=>?_) i <;> simp

#print axioms product_dilate
end FrontierCubature
end
