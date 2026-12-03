/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPublicDirichlet
import GramBetaPhysical

open MeasureTheory Distinct67
open scoped BigOperators Real
noncomputable section
namespace FortyBoxGram.Native

/-- Push a full group of common, left-only, or right-only monomial
coordinates through one side of its residual budget. The remaining
simplex moment is exactly the reciprocal-factorial operation used by
the rational marked kernel. The case of no coordinates is included. -/
theorem axis_integral (d : ℕ) (p : Fin d → ℕ) (m : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ v in Set.Ici (0:Fin d → ℝ), (∏ i, (v i)^(p i))*
      (if ∑ i, v i ≤ R then (R-∑ i, v i)^m else 0)) =
    (∏ i, ((p i).factorial:ℝ))*(m.factorial:ℝ)*R^((∑ i, p i)+d+m)/
      (((∑ i, p i)+d+m).factorial:ℝ) := by
  cases d with
  | zero =>
    rw [WPB.MB.integral_fin_zero]
    simp [hR]
    field_simp
  | succ d =>
    let f := fun t : ℝ => if t ∈ Set.Icc 0 R then (R-t)^m else 0
    have hm : Measurable f := (measurable_const.sub measurable_id).pow_const m |>.ite measurableSet_Icc measurable_const
    have hbound : ∃ C, ∀ t, |f t| ≤ C := by
      refine ⟨R^m,fun t => ?_⟩
      by_cases ht : t ∈ Set.Icc 0 R
      · simp only [f,if_pos ht,abs_pow,abs_of_nonneg (sub_nonneg.mpr ht.2)]
        exact pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1) m
      · change |if t ∈ Set.Icc 0 R then (R-t)^m else 0| ≤ R^m
        rw [if_neg ht,abs_zero]; exact pow_nonneg hR _
    have hsupp : ∃ q, ∀ t, q < t → f t=0 :=
      ⟨R,fun t h => if_neg (fun ht : t ∈ Set.Icc 0 R => (not_le.mpr h) ht.2)⟩
    have hsum := FortyBoxGram.PublicDirichlet.Raw.dirichlet_sum d p f hm hbound hsupp
    let k := (∑ i, p i)+d
    have red : (∫ t in Set.Ici (0:ℝ), t^k*f t) =
        (∫ t in (0:ℝ)..R, t^k*(R-t)^m) := by
      have e : (fun t : ℝ => t^k*f t) = (Set.Icc 0 R).indicator (fun t => t^k*(R-t)^m) := by
        funext t
        by_cases ht : t ∈ Set.Icc 0 R
        · rw [Set.indicator_of_mem ht,show f t=(R-t)^m from if_pos ht]
        · rw [Set.indicator_of_notMem ht,show f t=0 from if_neg ht,mul_zero]
      rw [e,setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_right.mpr (show Set.Icc (0:ℝ) R ⊆ Set.Ici 0 from fun _ ht => ht.1),
        integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hR]
    have orig : (∫ v in Set.Ici (0:Fin (d+1) → ℝ), (∏ i, (v i)^(p i))*
        (if ∑ i, v i ≤ R then (R-∑ i, v i)^m else 0)) =
        ∫ v in Set.Ici (0:Fin (d+1) → ℝ), (∏ i, (v i)^(p i))*f (∑ i, v i) := by
      refine setIntegral_congr_fun measurableSet_Ici fun v hv => ?_
      have hn : 0 ≤ ∑ i, v i := Finset.sum_nonneg (fun i _ => hv i)
      simp [f,Set.mem_Icc,hn]
    rw [orig,hsum]
    change _ * (∫ t in Set.Ici (0:ℝ), t^k*f t) = _
    rw [red,beta_int m k hR]
    change (∏ i, ((p i).factorial:ℝ))/(k.factorial:ℝ)*
      (((k.factorial:ℝ)*m.factorial*R^(k+m+1))/((k+m+1).factorial:ℝ)) = _
    have hk : k+m+1 = (∑ i, p i)+(d+1)+m := by dsimp [k]; omega
    rw [hk]
    field_simp
    <;> ring

end FortyBoxGram.Native
end
