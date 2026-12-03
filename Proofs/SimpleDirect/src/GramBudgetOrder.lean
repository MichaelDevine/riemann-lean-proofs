/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramCompactIntegral
import GramGroupedBeta
open MeasureTheory Filter Set
open scoped BigOperators Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxGram.Native

def budgetCell {d : ℕ} (θ : ℝ) (S T : Finset (Fin d)) (p : Fin d → ℕ) (m n : ℕ) : ℝ :=
  ∫ x in cube d θ, (∏ i,(x i)^(p i))*(∫ v in (0:ℝ)..max 0 (min (remLog θ S x) (remLog θ T x)),
    (remLog θ S x-v)^m*(remLog θ T x-v)^n)

def budgetSlice {d : ℕ} (θ : ℝ) (S T : Finset (Fin d)) (p : Fin d → ℕ) (m n : ℕ)
    (v : ℝ) (x : Fin d → ℝ) : ℝ :=
  if v≤remLog θ S x ∧ v≤remLog θ T x then (∏ i,(x i)^(p i))*(remLog θ S x-v)^m*(remLog θ T x-v)^n else 0

/-- Move the common-divisor coordinate ahead of the prime coordinates.
The two budget faces are retained simultaneously, including when a
zero-degree endpoint polynomial has nonzero boundary value. -/
theorem budgetCell_slices {d : ℕ} {θ : ℝ} (hθ : 0≤θ) (S T : Finset (Fin d)) (p : Fin d → ℕ) (m n : ℕ) :
    budgetCell θ S T p m n = ∫ v in (0:ℝ)..θ,∫ x in cube d θ,budgetSlice θ S T p m n v x := by
  let R := remLog θ S
  let Q := remLog θ T
  let M := fun x => max 0 (min (R x) (Q x))
  let G := fun (x : Fin d → ℝ) (v : ℝ) => (∏ i,(x i)^(p i))*(R x-v)^m*(Q x-v)^n
  let D := {a : (Fin d → ℝ) × ℝ | a.2≤R a.1 ∧ a.2≤Q a.1}
  let H := D.indicator (Function.uncurry G)
  have hR : Continuous R := by unfold R remLog; fun_prop
  have hQ : Continuous Q := by unfold Q remLog; fun_prop
  have hD : MeasurableSet D := (measurableSet_le measurable_snd (hR.measurable.comp measurable_fst)).inter
    (measurableSet_le measurable_snd (hQ.measurable.comp measurable_fst))
  have hG : Continuous (Function.uncurry G) := by
    unfold Function.uncurry G
    exact ((continuous_finsetProd _ fun i _ => ((continuous_apply i).comp continuous_fst).pow _).mul
      (((hR.comp continuous_fst).sub continuous_snd).pow m)).mul (((hQ.comp continuous_fst).sub continuous_snd).pow n)
  have hI : Integrable H ((volume.restrict (cube d θ)).prod (volume.restrict (Ioc 0 θ))) := by
    rw [Measure.prod_restrict]
    apply Integrable.indicator _ hD
    exact (hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (Set.Subset.refl _) Ioc_subset_Icc_self)
  have maxle (x : Fin d → ℝ) : M x≤θ := by
    have h : R x≤θ := sub_le_self _ (Finset.sum_nonneg fun i _ => le_max_left 0 (x i))
    exact max_le hθ ((min_le_left _ _).trans h)
  have Hval (x : Fin d → ℝ) (v : ℝ) : H (x,v)=budgetSlice θ S T p m n v x := by
    by_cases h : v≤R x ∧ v≤Q x
    · rw [show H (x,v) = G x v from Set.indicator_of_mem (show (x,v) ∈ D from h) _ , budgetSlice,if_pos h]
    · rw [show H (x,v) = 0 from Set.indicator_of_notMem (show (x,v) ∉ D from h) _ ,budgetSlice,if_neg h]
  have inner (x : Fin d → ℝ) : (∏ i,(x i)^(p i))*(∫ v in (0:ℝ)..M x,(R x-v)^m*(Q x-v)^n)=
      ∫ v in Ioc 0 θ, H (x,v) := by
    rw [intervalIntegral.integral_of_le (le_max_left _ _), ←integral_const_mul]
    have he : (∫ v in Ioc 0 (M x), (∏ i,(x i)^(p i))*((R x-v)^m*(Q x-v)^n)) =
        ∫ v in Ioc 0 (M x), G x v := by apply integral_congr_ae; exact Eventually.of_forall fun v => by dsimp [G]; ring
    rw [he]
    have hx (v : ℝ) (hv : 0<v) : v≤M x ↔ v≤R x ∧ v≤Q x := by
      simp only [M,le_max_iff,not_le.mpr hv,false_or,le_min_iff]
    have hi : (∫ v in Ioc 0 (M x),G x v) = ∫ v in Ioc 0 θ,(Ioc 0 (M x)).indicator (G x) v := by
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr (Ioc_subset_Ioc_right (maxle x))]
    rw [hi]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    change (Ioc 0 (M x)).indicator (G x) v=H (x,v)
    by_cases h : v≤M x
    · rw [indicator_of_mem (show v∈Ioc 0 (M x) from ⟨hv.1,h⟩),show H (x,v)=G x v from indicator_of_mem (show (x,v) ∈ D from (hx v hv.1).mp h) _]
    · rw [indicator_of_notMem (fun hmem : v∈Ioc 0 (M x) => h hmem.2),show H (x,v)=0 from indicator_of_notMem (show (x,v) ∉ D from fun hc => h ((hx v hv.1).mpr hc)) _]
  unfold budgetCell
  change (∫ x in cube d θ, (∏ i,(x i)^(p i))*(∫ v in (0:ℝ)..M x,(R x-v)^m*(Q x-v)^n))=_
  simp_rw [inner]
  rw [intervalIntegral.integral_of_le hθ,integral_integral_swap (f:=fun x v => H (x,v)) hI]
  simp_rw [Hval]
end FortyBoxGram.Physical
end
