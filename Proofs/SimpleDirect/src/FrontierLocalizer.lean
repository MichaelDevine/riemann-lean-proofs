/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   RH positivity of the compressed ten-bin full Hermitian and quadratic localizer. -/
import FrontierTermValue
noncomputable section
open MeasureTheory Distinct67 Filter
open scoped BigOperators
namespace Frontier318
def flag (repeated : Bool) (m : ℕ) : ℝ :=
  if repeated then if 2 ≤ m then 1 else 0 else if m=1 then 1 else 0
def mu (repeated : Bool) : ℕ := if repeated then 2 else 1

theorem padded_sum {ι E : Type*} [Fintype ι] [AddCommMonoid E]
    (b : ι → Fin 10) (f : Fin 10 × ι → E) :
    (∑ p : Fin 10 × ι, if p.1=b p.2 then f p else 0)=∑ i,f (b i,i) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]; simp

def uGram {ι κ : Type*} [Fintype κ] (u : κ → ι → ℚ) (i j : ι) : ℚ := ∑ k,u k i*u k j

theorem localized {ι κ : Type} [Fintype ι] [Fintype κ]
    (rh : RiemannHypothesis) (w : TMA.HeightWeight) (repeated : Bool)
    (c : ι → Column) (hb : ∀ i,(c i).bin < 10) (hv : ∀ i,(c i).w∈FrontierWords.words)
    (u : κ → ι → ℚ) :
    MomentNonneg w (fun T z=>flag repeated (Zeta23.zeroMult z) *
      ∑ i,∑ j,((uGram u i j):ℝ)*
        (interpret (field FrontierWords.psi T z) (lfTerms (mu repeated) (c i) (c j))).re) := by
  classical
  let b : ι → Fin 10:=fun i=>⟨(c i).bin,hb i⟩
  let A : Matrix κ (Fin 10×ι) ℝ := fun k p=>if p.1=b p.2 then u k p.2 else 0
  let H:=A.conjTranspose*A
  let v := fun i=>loc (c i).anti (c i).w
  have hH : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hentry (p q : Fin 10×ι) : H p q=if p.1=b p.2 then (if q.1=b q.2 then (uGram u p.2 q.2:ℝ) else 0) else 0 := by
    change (∑ k,star (A k p)*A k q)=_
    by_cases hp:p.1=b p.2 <;> by_cases hq:q.1=b q.2 <;>
      simp [H,A,Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial,hp,hq,uGram,Rat.cast_sum]
  let ψ:ℝ:=FrontierWords.psi
  have hψ : 0 < ψ := by norm_num [ψ,FrontierWords.psi]
  have hψ1 : ψ < 1 := by norm_num [ψ,FrontierWords.psi]
  have hmask (m:ℕ): 0 ≤ flag repeated m ∧ flag repeated m ≤ 1 := by unfold flag; split_ifs <;> norm_num
  have hlow (m:ℕ) (h:m < mu repeated) : flag repeated m=0 := by
    cases repeated <;> simp [flag,mu] at * <;> omega
  have pos:=(inputs_of_RH rh).loc w FrontierBoxKernel.win hψ hψ1 letters
    (fun i=>FrontierWords.letterRegular i.isLt) ι v (fun i=>loc_len (hv i) _) H hH
    (mu repeated) (flag repeated) hmask hlow
  intro ε hε
  filter_upwards [pos (ε/100) (by positivity),eventually_gt_atTop (1:ℝ)] with T ⟨a,ha,he⟩ ht
  refine ⟨100*a,(ha.mul_left 100).congr_fun (fun z=>?_),?_⟩
  · let x := fun i=>(v i).eval letters ψ T z
    let e := Mo FrontierBoxKernel.win ψ T z - ((mu repeated:ℕ):ℂ) • ccStar FrontierBoxKernel.win
    have hp (i:ι) : x i=sample (field ψ T z) (normal (c i)) := by
      rw [show x i=_ from loc_value (hv i) (c i).anti ψ T z]
      cases h:(c i).anti <;> simp [normal,sample,value,h]
    have factor (p q : Fin 10×ι) : H p q*(e p.1 q.1*x p.2*star (x q.2)).re=
        if p.1=b p.2 then (if q.1=b q.2 then (uGram u p.2 q.2:ℝ)*(e p.1 q.1*x p.2*star (x q.2)).re else 0) else 0 := by
      rw [hentry]; split_ifs <;> simp
    have local_eq : locForm FrontierBoxKernel.win ψ T (mu repeated) H x z=
        ∑ i,∑ j,(uGram u i j:ℝ)*(e (b i) (b j)*x i*star (x j)).re := by
      unfold locForm
      change (∑ p,∑ q,H p q*(e p.1 q.1*x p.2*star (x q.2)).re)=_
      simp_rw [factor]
      simp only [Finset.sum_ite_irrel,Finset.sum_const_zero]
      rw [padded_sum]; simp_rw [padded_sum]
    symm
    change 100*(TMA.cw w.h T z*(flag repeated _ * locForm _ _ _ _ _ x _))=_
    rw [local_eq]
    have form : 100*(∑ i,∑ j,(uGram u i j:ℝ)*(e (b i) (b j)*x i*star (x j)).re)=
        ∑ i,∑ j,(uGram u i j:ℝ)*(interpret (field FrontierWords.psi T z) (lfTerms (mu repeated) (c i) (c j))).re := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      have hh:=physical_entry hψ hψ1.le ht (z:ℂ) (mu repeated) (b i) (b j)
      change 100*e (b i) (b j)=entry ψ T z (mu repeated) (c i).bin (c j).bin at hh
      rw [lf_value,←hh,hp,hp]
      rw [show (100:ℂ)*e (b i) (b j)*(sample (field ψ T z) (normal (c i))*star (sample (field ψ T z) (normal (c j))))=
        ((100:ℝ):ℂ)*(e (b i) (b j)*sample (field ψ T z) (normal (c i))*star (sample (field ψ T z) (normal (c j)))) by push_cast; ring,
        Complex.re_ofReal_mul]
      ring
    rw [←form]; ring
  · linarith
#print axioms localized
end Frontier318
end
