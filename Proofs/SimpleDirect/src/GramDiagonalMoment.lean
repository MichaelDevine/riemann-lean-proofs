/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramWeightedTrace
import MixedPhysicalLimit

open MeasureTheory Filter Topology Complex BHB BHB.M2 BHB.MTP
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

theorem midpoint_self (g : FortyBoxMellin.Family) : midFamily g g=g := by
  cases g with
  | mk f hf =>
    unfold midFamily
    congr 1
    funext y k
    change (f y k+f y k)/2=f y k
    ring

theorem detector_mono (l : Label) (i : ℕ) {θ T : ℝ} (hθ : 0<θ) (ht : θ≤1) (hT : 1<T) (z : ℂ) :
    Mixed.physicalDetector l (Polynomial.X^(i+1)) θ T z =
      deriv riemannZeta z*FortyBoxTrace.BHB.Bmol (FortyBoxMellin.marked l (i+1) θ).toTrace θ T z/(Real.log T:ℂ) := by
  unfold Mixed.physicalDetector FortyBoxTrace.BHB.Bmol
  apply congrArg (fun v : ℂ => deriv riemannZeta z*v/(Real.log T:ℂ))
  refine Finset.sum_congr rfl fun k hk => ?_
  change _=((FortyBoxMellin.marked l (i+1) θ).toTrace.coeff θ T k:ℂ)*(k:ℂ)^(-z)
  rw [FortyBoxMellin.marked_phys l (i+1) hθ ht hT hk]
  simp only [monomialCoeff,LowBand.bcoefP,Polynomial.eval_pow,Polynomial.eval_X]

theorem diagonal_sum (rh : RiemannHypothesis) (l : Label) (i : ℕ) (w : Weight) {θ T : ℝ}
    (hθ : 0<θ) (ht : θ≤1) (hT : 2≤T) :
    let g := FortyBoxMellin.marked l (i+1) θ
    let D := Mixed.physicalDetector l (Polynomial.X^(i+1)) θ T
    HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z * (D z*star (D z)).re)
      (FortyBoxTrace.BHB.S2 g.toTrace w.h θ T/(Real.log T)^2) := by
  let g := FortyBoxMellin.marked l (i+1) θ
  have ht1 : 1<T := by linarith
  have hp := Real.log_pos ht1
  have H := (FortyBoxTrace.BHB.Red.summable_S2 g.toTrace rh w hθ hT).hasSum.mul_right ((Real.log T)^2)⁻¹
  change HasSum _ (FortyBoxTrace.BHB.S2 g.toTrace w.h θ T/(Real.log T)^2)
  rw [div_eq_mul_inv]
  apply H.congr_fun
  intro z
  rw [detector_mono l i hθ ht ht1,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq,norm_div,Complex.norm_of_nonneg hp.le]
  unfold TMA.cw
  ring

/-- A genuine RH-only diagonal second moment for every physical monomial
mark. The signed-word table uses only its finiteness. -/
theorem physical_diagonal_moment (rh : RiemannHypothesis) (l : Label) (hl : ValidLabel l)
    (i : ℕ) (w : Weight) {θ : ℝ} (hθ : 0<θ) (ht : θ<1/2) :
    ∃ G : ℝ, Distinct67.MomentLimit w.toHeightWeight (fun T z =>
      (Mixed.physicalDetector l (Polynomial.X^(i+1)) θ T z*star (Mixed.physicalDetector l (Polynomial.X^(i+1)) θ T z)).re) G := by
  let r : ℝ := 1/200
  let C := markedTraceLimit l l i i w θ r
  let g := FortyBoxMellin.marked l (i+1) θ
  have hkap : 0<w.kap1 := zero_lt_one.trans_le (BHB.Final.one_le_kap1 w.toHeightWeight)
  have H := marked_weighted_trace rh l l hl hl i i w hθ ht (ρ:=r) (by norm_num [r]) (by dsimp [r]; linarith)
  have hpol (T : ℝ) : polarTrace l l i i w θ T = 2*FortyBoxTrace.BHB.S2 g.toTrace w.h θ T := by
    simp only [polarTrace,midpoint_self,g]; ring
  have hlim : Tendsto (fun T : ℝ => (FortyBoxTrace.BHB.S2 g.toTrace w.h θ T/Real.log T^2)/TMA.Dsc T)
      atTop (nhds (π*C)) := by
    apply (H.const_mul π).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T ht1
    rw [hpol,TMA.Dsc,normDen]; field_simp <;> ring
  refine ⟨π*C/w.kap1,?_⟩
  intro ε hε
  have hh := (Metric.tendsto_nhds.mp hlim) ε hε
  filter_upwards [hh,eventually_ge_atTop (2:ℝ)] with T h T₂
  refine ⟨_,diagonal_sum rh l i w hθ (by linarith) T₂,?_⟩
  have hT : 1<T := by linarith
  have hD : 0<TMA.Dsc T := by unfold TMA.Dsc; exact div_pos (mul_pos (zero_lt_one.trans hT) (Real.log_pos hT)) (by positivity)
  have e : w.kap1*(π*C/w.kap1)=π*C := by field_simp [hkap.ne']
  change |FortyBoxTrace.BHB.S2 g.toTrace w.h θ T/Real.log T^2-w.kap1*(π*C/w.kap1)*TMA.Dsc T|≤ε*TMA.Dsc T
  rw [e]
  rw [Real.dist_eq,div_sub' hD.ne',abs_div,abs_of_pos hD] at h
  simpa only [mul_comm (TMA.Dsc T)] using ((div_lt_iff₀ hD).mp h).le
end FortyBoxGram.Physical
end
