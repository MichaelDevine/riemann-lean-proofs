/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramUniversalValue
import GramDiagonalMoment
open MeasureTheory Filter Topology Complex BHB BHB.M2 BHB.MTP
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def traceD (g : FortyBoxMellin.Family) (θ T : ℝ) (z : ℂ) :=
  deriv riemannZeta z*FortyBoxTrace.BHB.Bmol g.toTrace θ T z/(Real.log T:ℂ)

theorem traceD_mid (g h : FortyBoxMellin.Family) (θ T : ℝ) (z : ℂ) :
    traceD (midFamily g h) θ T z=(traceD g θ T z+traceD h θ T z)/2 := by
  have H : FortyBoxTrace.BHB.Bmol (midFamily g h).toTrace θ T z=
      (FortyBoxTrace.BHB.Bmol g.toTrace θ T z+FortyBoxTrace.BHB.Bmol h.toTrace θ T z)/2 := by
    unfold FortyBoxTrace.BHB.Bmol
    rw [←Finset.sum_add_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [FortyBoxTrace.BHB.bcoef,FortyBoxMellin.Family.toTrace,midFamily]
    push_cast; ring
  unfold traceD; rw [H]; ring

theorem traceD_sum (rh : RiemannHypothesis) (g : FortyBoxMellin.Family) (w : Weight)
    {θ T : ℝ} (hθ : 0<θ) (hT : 2≤T) : HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
      TMA.cw w.h T z*(traceD g θ T z*star (traceD g θ T z)).re)
      (FortyBoxTrace.BHB.S2 g.toTrace w.h θ T/Real.log T^2) := by
  have H := (FortyBoxTrace.BHB.Red.summable_S2 g.toTrace rh w hθ hT).hasSum.mul_right ((Real.log T)^2)⁻¹
  rw [div_eq_mul_inv]
  apply H.congr_fun
  intro z
  rw [traceD,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq,norm_div,Complex.norm_of_nonneg (Real.log_pos (by linarith : 1<T)).le]
  unfold TMA.cw; ring

private theorem polar_re (a b : ℂ) : (a*star b).re =
    2*((a+b)/2*star ((a+b)/2)).re-(a*star a).re/2-(b*star b).re/2 := by
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re,
    Complex.add_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

theorem marked_pair_sum (rh : RiemannHypothesis) (l r : Label) (i j : ℕ) (w : Weight)
    {θ T : ℝ} (hθ : 0<θ) (ht : θ≤1) (hT : 2≤T) :
    HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z *
      (Mixed.physicalDetector l (Polynomial.X^(i+1)) θ T z*star (Mixed.physicalDetector r (Polynomial.X^(j+1)) θ T z)).re)
      (polarTrace l r i j w θ T/(2*Real.log T^2)) := by
  let g := FortyBoxMellin.marked l (i+1) θ
  let h := FortyBoxMellin.marked r (j+1) θ
  have H := (((traceD_sum rh (midFamily g h) w hθ hT).mul_left 2).sub ((traceD_sum rh g w hθ hT).mul_left (1/2))).sub
    ((traceD_sum rh h w hθ hT).mul_left (1/2))
  have Hs : 2*(FortyBoxTrace.BHB.S2 (midFamily g h).toTrace w.h θ T/Real.log T^2)-
      (1/2)*(FortyBoxTrace.BHB.S2 g.toTrace w.h θ T/Real.log T^2)-
      (1/2)*(FortyBoxTrace.BHB.S2 h.toTrace w.h θ T/Real.log T^2) =
      polarTrace l r i j w θ T/(2*Real.log T^2) := by unfold polarTrace; dsimp only [g,h]; ring
  rw [←Hs]
  apply H.congr_fun
  intro z
  have hT1 : 1<T := by linarith
  have hgl : Mixed.physicalDetector l (Polynomial.X^(i+1)) θ T z=traceD g θ T z := detector_mono l i hθ ht hT1 z
  have hhr : Mixed.physicalDetector r (Polynomial.X^(j+1)) θ T z=traceD h θ T z := detector_mono r j hθ ht hT1 z
  rw [hgl,hhr,polar_re (traceD g θ T z) (traceD h θ T z),traceD_mid g h]
  ring

/-- Weighted detector Gram on the actual zeta-zero configuration, with a
compact continuum answer independent of the height weight. -/
theorem physical_detector_gram (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) (w : Weight) {θ ρ : ℝ} (hθ : 0<θ) (ht : θ<1/2) (hρ : 0<ρ) (hρθ : (2*ρ)*θ≤1/100) :
    Distinct67.MomentLimit w.toHeightWeight (fun T z =>
      (Mixed.physicalDetector l (Polynomial.X^(i+1)) θ T z*star (Mixed.physicalDetector r (Polynomial.X^(j+1)) θ T z)).re)
      (continuumValue l r i j θ ρ) := by
  have H := marked_weighted_trace rh l r hl hr i j w hθ ht hρ hρθ
  have H1 := H.const_mul π
  rw [trace_unit] at H1
  have hlim : Tendsto (fun T : ℝ => (polarTrace l r i j w θ T/(2*Real.log T^2))/TMA.Dsc T) atTop
      (nhds (w.kap1*continuumValue l r i j θ ρ)) := by
    apply H1.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    unfold normDen TMA.Dsc; field_simp <;> ring
  intro ε hε
  have hh := (Metric.tendsto_nhds.mp hlim) ε hε
  filter_upwards [hh,eventually_ge_atTop (2:ℝ)] with T h hT
  refine ⟨_,marked_pair_sum rh l r i j w hθ (by linarith) hT,?_⟩
  have hD : 0<TMA.Dsc T := by unfold TMA.Dsc; exact div_pos (mul_pos (by linarith) (Real.log_pos (by linarith))) (by positivity)
  rw [Real.dist_eq,div_sub' hD.ne',abs_div,abs_of_pos hD] at h
  simpa only [mul_comm (TMA.Dsc T)] using ((div_lt_iff₀ hD).mp h).le
end FortyBoxGram.Physical
end
