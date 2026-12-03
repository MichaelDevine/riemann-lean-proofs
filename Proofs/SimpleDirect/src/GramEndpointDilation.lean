/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPhysicalDilation
import GramPhysicalOuterIntegral
import GramTupleCoordinates

open MeasureTheory Distinct67 Complex BHB.MTP
open scoped BigOperators Real
noncomputable section
namespace FortyBoxGram.Physical

theorem endpoint_coord {d : ℕ} (T θ : ℝ) (hT : 1 < T) (p : Fin d → ℕ)
    (hp : ∀ i, (p i).Prime) (A : Finset (Fin d)) :
    endpoint (T^θ) (∏ i ∈ A, p i) = (Real.log T)*remLog θ A (fun i => un T (p i)) := by
  have ht : 0 < T := zero_lt_one.trans hT
  have hl : 0 < Real.log T := Real.log_pos hT
  have hprod : 0 < ∏ i ∈ A, p i := Finset.prod_pos fun i _ => (hp i).pos
  have hpR : ((∏ i ∈ A, p i:ℕ):ℝ) ≠ 0 := by exact_mod_cast hprod.ne'
  have hpos (i : Fin d) : 0 ≤ un T (p i) := div_nonneg (Real.log_natCast_nonneg _) hl.le
  rw [endpoint,Real.log_div (Real.rpow_pos_of_pos ht _).ne' hpR,Real.log_rpow ht,Nat.cast_prod]
  rw [Real.log_prod (fun i (_ : i ∈ A) => (show (p i:ℝ) ≠ 0 by exact_mod_cast (hp i).ne_zero))]
  simp only [remLog,max_eq_right (hpos _)]
  simp only [un,←Finset.sum_div]
  field_simp [hl.ne'] <;> ring

/-- Both sharp side budgets, the residual Lebesgue measure, and both
shifted arithmetic profiles dilate exactly, including intervals of length
zero. The resulting physical integral is independent of log T. -/
theorem endpoint_integral_scale (T θ : ℝ) (hT : 1 < T) (D X Y : ℕ) (A Q : ℝ)
    (ha : endpoint (T^θ) (D*X) = Real.log T*A) (hb : endpoint (T^θ) (D*Y) = Real.log T*Q)
    (g h : Distinct67.WPC.Tap) (e α ν β w : ℂ) :
    let L := Real.log T
    let F := Distinct67.WPC.BHB.MTP.AAm g θ (e+w)
    let G := Distinct67.WPC.BHB.MTP.QQm h θ e α ν β w
    endpointIntegral (T^θ) D X Y
      (Distinct67.WPC.BHB.MTP.AAm g (Real.log (T^θ)) (e/L+w/L))
      (Distinct67.WPC.BHB.MTP.QQm h (Real.log (T^θ)) (e/L) (α/L) (ν/L) (β/L) (w/L)) =
      (∫ v in (0:ℝ)..max 0 (min A Q), F (A-v)*G (Q-v))/(L:ℂ) := by
  let L := Real.log T
  have hl : 0 < L := Real.log_pos hT
  have hLc : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have ht : 0 < T := zero_lt_one.trans hT
  have hlog : Real.log (T^θ)=L*θ := by rw [Real.log_rpow ht,mul_comm]
  have hmin : max 0 (min (L*A) (L*Q)) = L*(max 0 (min A Q)) := by
    rw [mul_max_of_nonneg _ _ hl.le,mul_zero,mul_min_of_nonneg _ _ hl.le]
  dsimp only [endpointIntegral]
  rw [ha,hb,hlog,hmin,integral_dilate]
  let f := fun v : ℝ => Distinct67.WPC.BHB.MTP.AAm g θ (e+w) (A-v)*
    Distinct67.WPC.BHB.MTP.QQm h θ e α ν β w (Q-v)
  have ee (v : ℝ) :
    Distinct67.WPC.BHB.MTP.AAm g (L*θ) (e/L+w/L) (L*A-L*v)*
      Distinct67.WPC.BHB.MTP.QQm h (L*θ) (e/L) (α/L) (ν/L) (β/L) (w/L) (L*Q-L*v) =
      ((L:ℂ)⁻¹)^2*f v := by
    rw [←add_div,←mul_sub,←mul_sub,AAm_dilate hl.ne',QQm_dilate hl.ne']
    dsimp only [f]; ring
  change (L:ℂ)*(∫ u in (0:ℝ)..max 0 (min A Q),
    Distinct67.WPC.BHB.MTP.AAm g (L*θ) (e/L+w/L) (L*A-L*u)*
    Distinct67.WPC.BHB.MTP.QQm h (L*θ) (e/L) (α/L) (ν/L) (β/L) (w/L) (L*Q-L*u)) =
    (∫ v in (0:ℝ)..max 0 (min A Q), f v)/(L:ℂ)
  simp_rw [ee]
  rw [intervalIntegral.integral_const_mul]
  change (L:ℂ)*(((L:ℂ)⁻¹)^2*(∫ v in (0:ℝ)..max 0 (min A Q), f v)) = _/(L:ℂ)
  field_simp [hLc]

end FortyBoxGram.Physical
end
