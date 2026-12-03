/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Exact integration of translated bin polynomials on the reflected two-prime triangle. -/
import MixedPhysicalTwoCorner

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace FortyBoxPhysicalWords

def triangleAtom (R : ℝ) (i k j : ℕ) (x y : ℝ) :=
  (((R-x-y)/20)^j*y^k)*x^i

theorem atomSlice (R : ℝ) (i k j : ℕ) (x : ℝ) :
    (∫ y in 0..R-x, triangleAtom R i k j x y) =
      ((20^j:ℝ)⁻¹*FortyBoxMixedMoments.betaCoef k j) * ((R-x)^(k+j+1)*x^i) := by
  have eqn (y : ℝ) : triangleAtom R i k j x y =
      ((20^j:ℝ)⁻¹*x^i)*(((R-x-y)^j)*y^k) := by unfold triangleAtom; rw [div_pow]; ring
  simp_rw [eqn]
  rw [intervalIntegral.integral_const_mul,FortyBoxMixedMoments.beta_integral]
  unfold FortyBoxMixedMoments.betaCoef
  ring

theorem atomSliceContinuous (R : ℝ) (i k j : ℕ) :
    Continuous (fun x => ∫ y in 0..R-x, triangleAtom R i k j x y) := by
  simp_rw [atomSlice]
  fun_prop

def translated (c p h : ℕ) (x : ℝ) :=
  raw c h x*((((c/2+h:ℕ):ℝ)+x)/40)^p

theorem real_twoCorner (c p e q j h l : ℕ) :
    let cut := 20-(c/2+e/2+h+l)
    triangle (cut:ℝ) (fun x y => translated c p h x * translated e q l y *
      (((cut:ℝ)-x-y)/20)^j)/40^2 =
      (M40Mixed.twoCorner c p e q j h l:ℝ) := by
  dsimp only
  let cut := 20-(c/2+e/2+h+l)
  let R := (cut:ℝ)
  let A := fun i : ℕ => (M40Mixed.mono c p h i:ℝ)
  let B := fun k : ℕ => (M40Mixed.mono e q l k:ℝ)
  let F := fun i k x y => (A i*B k)*triangleAtom R i k j x y
  have point (x y : ℝ) : translated c p h x * translated e q l y * ((R-x-y)/20)^j =
      ∑ i ∈ Finset.range (p+2), ∑ k ∈ Finset.range (q+2), F i k x y := by
    unfold translated
    rw [← mono_expansion,← mono_expansion,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [A,B,F,triangleAtom]; ring
  have inside i k x : IntervalIntegrable (F i k x) volume 0 (R-x) := by
    apply Continuous.intervalIntegrable; dsimp [F,triangleAtom]; fun_prop
  have fiber (i k : ℕ) (x : ℝ) :
      (∫ y in 0..R-x, F i k x y) = (A i*B k)*(∫ y in 0..R-x, triangleAtom R i k j x y) := by
    exact intervalIntegral.integral_const_mul _ _
  have outside (i k : ℕ) :
      IntervalIntegrable (fun x => ∫ y in 0..R-x, F i k x y) volume 0 R := by
    simp_rw [fiber]
    exact (continuous_const.mul (atomSliceContinuous R i k j)).intervalIntegrable _ _
  have split (x : ℝ) :
      (∫ y in 0..R-x, ∑ i ∈ Finset.range (p+2), ∑ k ∈ Finset.range (q+2), F i k x y) =
        ∑ i ∈ Finset.range (p+2), ∑ k ∈ Finset.range (q+2), ∫ y in 0..R-x, F i k x y := by
    rw [intervalIntegral.integral_finsetSum (f:=fun i y => ∑ k ∈ Finset.range (q+2), F i k x y)
      (fun i _ => by
        convert IntervalIntegrable.sum (Finset.range (q+2)) (fun k _ => inside i k x) using 1
        funext y; simp [Finset.sum_apply])]
    simp_rw [intervalIntegral.integral_finsetSum (fun k _ => inside _ k x)]
  change (∫ x in 0..R, ∫ y in 0..R-x,
    translated c p h x * translated e q l y * ((R-x-y)/20)^j)/40^2 = _
  simp_rw [point,split]
  rw [intervalIntegral.integral_finsetSum (f:=fun i x => ∑ k ∈ Finset.range (q+2), ∫ y in 0..R-x, F i k x y)
      (fun i _ => by
        convert IntervalIntegrable.sum (Finset.range (q+2)) (fun k _ => outside i k) using 1
        funext x; simp [Finset.sum_apply]),Finset.sum_div]
  simp only [M40Mixed.twoCorner,cast_list_range,Rat.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun k _=>outside i k),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [fiber]
  rw [intervalIntegral.integral_const_mul]
  have H := real_simplex_two i k j cut
  change (A i*B k)*(triangle R (triangleAtom R i k j))/40^2 = (A i*B k)*_
  rw [mul_div_assoc]
  exact congrArg (fun t => (A i*B k)*t) H

#print axioms real_twoCorner
end FortyBoxPhysicalWords
end
