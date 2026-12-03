/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramTraceArithmetic
open MeasureTheory Filter Topology Complex BHB BHB.M2 BHB.MTP
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

theorem polarTrace_split (l r : Label) (i j : ℕ) (w : Weight) (θ T : ℝ) :
    let g := FortyBoxMellin.marked l (i+1) θ
    let h := FortyBoxMellin.marked r (j+1) θ
    polarTrace l r i j w θ T/normDen T =
      (4*traceError (midFamily g h) w θ T-traceError g w θ T-traceError h w θ T)+
      ((predPair g h w θ T+predPair h g w θ T+polarMainP l r i j θ w T)/(normDen T:ℂ)).re := by
  let g := FortyBoxMellin.marked l (i+1) θ
  let h := FortyBoxMellin.marked r (j+1) θ
  have four (x : ℂ) : ((4:ℂ)*x).re=4*x.re := by simp [Complex.mul_re]
  have H := congrArg Complex.re (predPair_mid g h w θ T)
  simp only [Complex.sub_re,Complex.add_re,four] at H
  dsimp only [polarTrace,polarMainP,traceError]
  rw [Complex.div_ofReal_re]
  simp only [Complex.add_re,Complex.sub_re,four]
  dsimp only [g,h] at H
  linear_combination (normDen T)⁻¹*H

/-- RH asymptotic for the actual multiplicity-indexed weighted zero trace.
Polarization gives the sum of the two ordered covariance contributions. -/
theorem marked_weighted_trace (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) (w : Weight) {θ ρ : ℝ} (hθ : 0<θ) (ht : θ<1/2) (hρ : 0<ρ) (hρθ : (2*ρ)*θ≤1/100) :
    Tendsto (fun T : ℝ => polarTrace l r i j w θ T/normDen T) atTop (nhds (markedTraceLimit l r i j w θ ρ)) := by
  let g := FortyBoxMellin.marked l (i+1) θ
  let h := FortyBoxMellin.marked r (j+1) θ
  have hgm := marked_M2pred_tendsto rh l r hl hr i j w hθ (by linarith) hρ hρθ
  have hmg := marked_M2pred_tendsto rh r l hr hl j i w hθ (by linarith) hρ hρθ
  have hp := marked_MainP_tendsto rh l r hl hr i j w hθ ht
  have hπ : (π:ℂ)≠0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpp : Tendsto (fun T : ℝ => polarMainP l r i j θ w T/(normDen T:ℂ)) atTop
      (nhds (-DDc radius (polarLead l r i j θ w)/(π:ℂ))) := by
    have HH := hp.const_mul (-((π:ℂ)⁻¹))
    have HHL : Tendsto (fun T : ℝ => -((π:ℂ)⁻¹)*((-(π:ℂ)/(T:ℂ))*((Real.log T:ℂ)^3)⁻¹*polarMainP l r i j θ w T))
        atTop (nhds (-DDc radius (polarLead l r i j θ w)/(π:ℂ))) := by
      convert HH using 1 <;> ring
    apply HHL.congr'
    apply Eventually.of_forall
    intro T
    simp only [normDen,ofReal_mul,ofReal_pow,div_eq_mul_inv,mul_inv_rev]
    field_simp [hπ] <;> ring
  have hh : Tendsto (fun T : ℝ => 4*traceError (midFamily g h) w θ T-traceError g w θ T-traceError h w θ T)
      atTop (nhds 0) := by
    simpa only [mul_zero,sub_zero] using ((((marked_trace_error (midFamily g h) rh w hθ ht).const_mul 4).sub
      (marked_trace_error g rh w hθ ht)).sub (marked_trace_error h rh w hθ ht))
  have hc : Tendsto (fun T : ℝ => ((predPair g h w θ T+predPair h g w θ T+polarMainP l r i j θ w T)/(normDen T:ℂ)).re)
      atTop (nhds (markedTraceLimit l r i j w θ ρ)) := by
    have H := Complex.continuous_re.continuousAt.tendsto.comp ((hgm.add hmg).add hpp)
    simpa only [Function.comp_def,markedTraceLimit,add_div,normDen,ofReal_mul,ofReal_pow,sub_eq_add_neg,neg_div,g,h] using H
  apply (show Tendsto _ _ (nhds (markedTraceLimit l r i j w θ ρ)) from by simpa only [zero_add] using hh.add hc).congr'
  exact Eventually.of_forall fun T => (polarTrace_split l r i j w θ T).symm
end FortyBoxGram.Physical
end
