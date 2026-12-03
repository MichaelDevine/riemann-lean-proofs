/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   One sharp-box integration step with an arbitrary residual cutoff. -/
import FrontierTranslatedPower
noncomputable section
open MeasureTheory FrontierWords FrontierMixedTable
open scoped BigOperators
namespace FrontierCubature

theorem clipped_tail (c p j:ℕ) (hj:0<j) (e r R:ℝ) (he:e≤R) (hr:r≤R) :
    (∫ t in e..R,affine c t*t^p*ramp j r t)=
      (∫ t in e..max e r,affine c t*t^p*(r-t)^j) := by
  let F:=fun t:ℝ=>affine c t*t^p*ramp j r t
  have hc:Continuous F:=(affine_continuous c |>.mul (continuous_id.pow p)).mul (ramp_continuous _ _)
  change (∫ t in e..R,F t)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=max e r)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have Z : (∫ t in max e r..R,F t)=0 := by
    rw [intervalIntegral.integral_of_le (max_le he hr)]
    apply setIntegral_eq_zero_of_forall_eq_zero; intro t ht
    have high : r≤t:=(le_max_right e r).trans ht.1.le
    simp [F,ramp,max_eq_right (sub_nonpos.mpr high),zero_pow hj.ne']
  rw [Z,add_zero]
  by_cases h:e≤r
  · rw [max_eq_right h]
    apply intervalIntegral.integral_congr
    intro t ht; rw [Set.uIcc_of_le h] at ht
    simp [F,ramp,max_eq_left (sub_nonneg.mpr ht.2)]
  · simp [max_eq_left (le_of_not_ge h)]

theorem cell_step (c p j:ℕ) (hj:0<j) (r:ℝ) :
    (∫ t in left c..right c,affine c t*t^p*ramp j r t)=
      (∑ i ∈ Finset.range (p+2),(coef c p 0 i:ℝ)*(beta i j:ℝ)*ramp (i+j+1) r (ep c 0))-
      (∑ i ∈ Finset.range (p+2),(coef c p 1 i:ℝ)*(beta i j:ℝ)*ramp (i+j+1) r (ep c 1)) := by
  let R:=max (right c) r
  let F:=fun t:ℝ=>affine c t*t^p*ramp j r t
  have hc:Continuous F:=(affine_continuous c |>.mul (continuous_id.pow p)).mul (ramp_continuous _ _)
  have hab:left c≤right c:=by unfold left right;linarith
  have A:=clipped_tail c p j hj (ep c 0:ℝ) r R (by rw [ep_zero];exact hab.trans (le_max_left _ _)) (le_max_right _ _)
  have B:=clipped_tail c p j hj (ep c 1:ℝ) r R (by rw [ep_one];exact le_max_left _ _) (le_max_right _ _)
  rw [face_integral,ep_zero] at A
  rw [face_integral,ep_one] at B
  rw [ep_zero,ep_one,←A,←B]
  exact eq_sub_of_add_eq (intervalIntegral.integral_add_adjacent_intervals
    (b:=right c) (hc.intervalIntegrable (left c) _) (hc.intervalIntegrable _ R))

theorem interval_sum {α:Type*} (xs:List α) (f:α→ℝ→ℝ) (a b:ℝ) (hc:∀s,Continuous (f s)) :
    (∫ t in a..b,(xs.map fun v=>f v t).sum)=(xs.map fun v=>∫ t in a..b,f v t).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have cont (as:List α):Continuous (fun t=>(as.map fun v=>f v t).sum):=by
      induction as with
      | nil => simpa using (continuous_const : Continuous (fun _ : ℝ=>(0:ℝ)))
      | cons a as ih => simpa [Pi.add_def] using (hc a).add ih
    simp only [List.map_cons,List.sum_cons]
    rw [intervalIntegral.integral_add ((hc x).intervalIntegrable _ _) ((cont xs).intervalIntegrable _ _),ih]

#print axioms cell_step
end FrontierCubature
end
