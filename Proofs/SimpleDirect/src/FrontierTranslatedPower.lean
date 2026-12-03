/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Exact translated monomials of the centered affine ten-box channels. -/
import FrontierMixedTable
import FrontierWords
import MixedBetaIntegral
noncomputable section
open MeasureTheory FrontierWords FrontierMixedTable
open scoped BigOperators
namespace FrontierCubature

theorem ep_zero (c : ℕ) : (ep c 0:ℝ)=left c := by simp [ep,left]
theorem ep_one (c : ℕ) : (ep c 1:ℝ)=right c := by simp [ep,right]
theorem affine_translate (c h : ℕ) (x:ℝ) :
  affine c ((ep c h:ℝ)+x)=(poly0 c h:ℝ)+(poly1 c:ℝ)*x := by
  unfold affine poly0 poly1 ep
  split_ifs <;> push_cast <;> ring

theorem translate_sum (p : ℕ) (b:ℚ) (x:ℝ) :
    ∑ i ∈ Finset.range (p+1), (translate p b i:ℝ)*x^i=((b:ℝ)+x)^p := by
  rw [add_comm (b:ℝ) x,add_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i≤p:=by have := Finset.mem_range.mp hi; omega
  simp only [FrontierMixedTable.translate,if_pos h,Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow]
  ring

theorem coef_sum (c p h : ℕ) (x:ℝ) :
    ∑ i ∈ Finset.range (p+2), (coef c p h i:ℝ)*x^i =
      affine c ((ep c h:ℝ)+x)*((ep c h:ℝ)+x)^p := by
  let A:=fun i:ℕ=>(translate p (ep c h) i:ℝ)
  have hA : ∑ i ∈ Finset.range (p+2), A i*x^i=((ep c h:ℝ)+x)^p := by
    rw [Finset.sum_range_succ,show A (p+1)=0 by simp [A,FrontierMixedTable.translate]]
    simpa [A] using translate_sum p (ep c h) x
  have sp (i:ℕ) : (coef c p h i:ℝ)*x^i=(poly0 c h:ℝ)*(A i*x^i)+
      (poly1 c:ℝ)*(if i=0 then 0 else A (i-1)*x^i) := by
    by_cases h0:i=0 <;> simp [coef,h0,A,show 0 < i ↔ i≠0 from Nat.pos_iff_ne_zero] <;> ring
  simp_rw [sp]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hA,Finset.sum_range_succ']
  simp only [Nat.add_one_ne_zero,if_false,Nat.add_succ_sub_one,Nat.add_zero,ite_true,add_zero,pow_succ]
  simp_rw [←mul_assoc]
  rw [←Finset.sum_mul,show ∑ i ∈ Finset.range (p+1), A i*x^i=((ep c h:ℝ)+x)^p from translate_sum _ _ _,
    affine_translate]
  ring

def ramp (j:ℕ) (r t:ℝ) := (max (r-t) 0)^j

theorem ramp_continuous (j:ℕ) (r:ℝ) : Continuous (ramp j r) := by
  unfold ramp; fun_prop

theorem face_integral (c p h j : ℕ) (r:ℝ) :
    (∫ t in (ep c h:ℝ)..(max (ep c h:ℝ) r),affine c t*t^p*(r-t)^j) =
      ∑ i ∈ Finset.range (p+2), (coef c p h i:ℝ)*(beta i j:ℝ)*ramp (i+j+1) r (ep c h) := by
  let e:ℝ:=(ep c h:ℝ)
  by_cases hr:e≤r
  · rw [max_eq_right hr]
    let F:=fun t:ℝ=>affine c t*t^p*(r-t)^j
    have sh := intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=r-e) F e
    simp only [zero_add,sub_add_cancel] at sh
    change (∫ t in e..r,F t)=_
    rw [←sh]
    have eF (x:ℝ) : F (x+e)=∑ i ∈ Finset.range (p+2),(coef c p h i:ℝ)*(((r-e)-x)^j*x^i) := by
      dsimp only [F]
      rw [add_comm x e,←coef_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [show r-(e+x)=r-e-x by ring]; ring
    simp_rw [eF]
    rw [intervalIntegral.integral_finsetSum (fun _ _=>Continuous.intervalIntegrable (by fun_prop) _ _)]
    apply Finset.sum_congr rfl; intro i _
    rw [intervalIntegral.integral_const_mul,FortyBoxMixedMoments.beta_integral]
    change _ = _*_*(max (r-e) 0)^(i+j+1)
    rw [max_eq_left (sub_nonneg.mpr hr)]
    simp only [beta,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Nat.cast_mul]
    ring
  · have hr' : r≤e:=le_of_not_ge hr
    rw [max_eq_left hr',intervalIntegral.integral_same]
    apply Eq.symm
    apply Finset.sum_eq_zero; intro i _
    change _*_*(max (r-e) 0)^(i+j+1)=0
    rw [max_eq_right (sub_nonpos.mpr hr'),zero_pow (Nat.succ_ne_zero _)]; ring

#print axioms face_integral
end FrontierCubature
end
