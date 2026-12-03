/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Sharp triangular clipping and inclusion-exclusion of physical rectangular bins. -/
import MixedPhysicalPairCorner
import MixedPhysicalSingle

noncomputable section
open MeasureTheory
namespace FortyBoxPhysicalWords

theorem rectangle_triangle {R A B : ℝ} (hr : 0≤R) (ha : R≤A) (hb : R≤B)
    (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F))
    (cut : ∀ x y, 0≤x → 0≤y → R≤x+y → F x y=0) :
    (∫ x in 0..A, ∫ y in 0..B, F x y) = triangle R F := by
  let g := fun x => ∫ y in (0:ℝ)..B, F x y
  have hg : Continuous g := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 B
  have ib : (∫ x in R..A, g x) = 0 := by
    rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) (fun x hx => ?_),intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le ha] at hx
    dsimp [g]
    rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) (fun y hy => ?_),intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le (hr.trans hb)] at hy
    exact cut _ _ (hr.trans hx.1) hy.1 (by linarith [hx.1,hy.1])
  change (∫ x in 0..A, g x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=R) (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),ib,add_zero]
  unfold triangle
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hr] at hx
  change (∫ y in 0..B,F x y) = _
  have hFx : Continuous (F x) := hF.comp (continuous_const.prodMk continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=R-x) (hFx.intervalIntegrable _ _) (hFx.intervalIntegrable _ _)]
  suffices h : (∫ y in R-x..B,F x y)=0 by rw [h,add_zero]
  rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) (fun y hy => ?_),intervalIntegral.integral_zero]
  rw [Set.uIcc_of_le (by linarith [hx.1])] at hy
  exact cut _ _ hx.1 (by linarith [hx.2,hy.1]) (by linarith [hy.1])

theorem shift_span (f : ℝ → ℝ) (a N : ℝ) :
    (∫ t in a..(a+N/40), f t) = (∫ x in 0..N, f (a+x/40))/40 := by
  have H := intervalIntegral.integral_comp_mul_add (a:=0) (b:=N) f (c:=(1/40:ℝ)) (by norm_num) a
  have e (x : ℝ) : a+x/40=1/40*x+a := by ring
  simp_rw [e,H]
  simp only [mul_zero, zero_add,smul_eq_mul]
  ring

/-- Alternating four common tails give exactly one rectangular integral.
No sign, separability or order on the two coordinates is assumed. -/
theorem rectangle_difference (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F))
    (a A b B m : ℝ) :
    (∫ x in a..A, ∫ y in b..B, F x y) =
    (∫ x in a..m, ∫ y in b..m,F x y) - (∫ x in A..m, ∫ y in b..m,F x y) -
    (∫ x in a..m, ∫ y in B..m,F x y) + (∫ x in A..m, ∫ y in B..m,F x y) := by
  have cg (k : ℝ) : Continuous (fun x => ∫ y in k..m,F x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _
  have spl (k : ℝ) := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (a:=a) (b:=A) (c:=m) ((cg k).intervalIntegrable _ _) ((cg k).intervalIntegrable _ _)
  have inner (x : ℝ) : (∫ y in b..B,F x y) =
      (∫ y in b..m,F x y)-(∫ y in B..m,F x y) := by
    have cx : Continuous (F x) := hF.comp (continuous_const.prodMk continuous_id)
    have H := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (a:=b) (b:=B) (c:=m) (cx.intervalIntegrable _ _) (cx.intervalIntegrable _ _)
    linarith
  simp_rw [inner]
  rw [intervalIntegral.integral_sub ((cg b).intervalIntegrable _ _) ((cg B).intervalIntegrable _ _)]
  linarith [spl b,spl B]

#print axioms rectangle_difference
end FortyBoxPhysicalWords
end
