/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramGammaMainLimit
import GramPrimeMainLimit
import GramPrimeReduction

open MeasureTheory Filter Topology Complex BHB BHB.M2 BHB.MTP
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def normDen (T : ℝ) : ℝ := T*Real.log T^3

def traceError (g : FortyBoxMellin.Family) (w : Weight) (θ T : ℝ) : ℝ :=
  (FortyBoxTrace.BHB.S2 g.toTrace w.h θ T-
      ((predPair g g w θ T).re+(FortyBoxMellin.BHB.MainP g w.h θ T).re))/normDen T

theorem marked_trace_error (g : FortyBoxMellin.Family) (rh : RiemannHypothesis) (w : Weight)
    {θ : ℝ} (hθ : 0<θ) (ht : θ<1/2) : Tendsto (traceError g w θ) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let v := ε/4
  have hv : 0<v := div_pos he (by norm_num)
  obtain ⟨N1,h1⟩ := FortyBoxTrace.BHB.S2_reduction g.toTrace rh w hθ ht v hv
  obtain ⟨N2,h2⟩ := FortyBoxTrace.BHB.PrimeLin_sub_MainP g.toTrace w hθ ht v hv
  obtain ⟨N3,h3⟩ := BHB.Red.negl_of_power (by linarith : 1/2+θ<1) 5
    (FortyBoxTrace.BHB.M2.M2inf_sub_M2pred_le g.toTrace w hθ ht) hv
  filter_upwards [eventually_ge_atTop N1,eventually_ge_atTop N2,eventually_ge_atTop N3,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with T hT1 hT2 hT3 hT hL
  let S := FortyBoxTrace.BHB.S2 g.toTrace w.h θ T
  let M := FortyBoxTrace.BHB.M2inf g.toTrace w.h θ T
  let P := FortyBoxTrace.BHB.PrimeLin g.toTrace w.h θ T
  let N := FortyBoxTrace.BHB.M2.M2pred g.toTrace w θ T
  let Q := FortyBoxMellin.BHB.MainP g w.h θ T
  let D := normDen T
  have hD : 0<D := mul_pos (zero_lt_one.trans hT) (pow_pos (Real.log_pos hT) _)
  have hS : |S-(M+P.re)| ≤ v*D := (h1 T hT1).trans_eq (by dsimp only [D,normDen]; ring)
  have hP : |P.re-Q.re|≤v*D := (Complex.abs_re_le_norm (P-Q)).trans
    ((h2 T hT2).trans_eq (by dsimp only [D,normDen]; ring))
  have hM : |M-N|≤v*D := (h3 T hT3).trans (by
    dsimp only [D,normDen]; nlinarith [mul_nonneg (mul_nonneg hv.le (zero_lt_one.trans hT).le)
        (sub_nonneg.mpr ((show 1≤Real.log T^3 from one_le_pow₀ hL)))])
  rw [Real.dist_eq,sub_zero,traceError,predPair_self,Complex.ofReal_re,abs_div,abs_of_pos hD]
  apply (div_lt_iff₀ hD).mpr
  change |S-(N+Q.re)| < ε*D
  have eq : S-(N+Q.re)=(S-(M+P.re))+(M-N)+(P.re-Q.re) := by ring
  rw [eq]
  have tr := (abs_add_le ((S-(M+P.re))+(M-N)) (P.re-Q.re)).trans
    (add_le_add (abs_add_le (S-(M+P.re)) (M-N)) (le_refl (|P.re-Q.re|)))
  refine tr.trans_lt ?_
  dsimp only [v] at hS hM hP
  nlinarith [mul_pos he hD]

theorem predPair_mid (g h : FortyBoxMellin.Family) (wt : Weight) (θ T : ℝ) :
    4*predPair (midFamily g h) (midFamily g h) wt θ T-predPair g g wt θ T-predPair h h wt θ T=
    predPair g h wt θ T+predPair h g wt θ T := by
  let y := ymol θ T
  have hbase (k t : ℕ) : 4*basePair (midFamily g h) (midFamily g h) y k t =
      basePair g g y k t+basePair g h y k t+basePair h g y k t+basePair h h y k t := by
    dsimp only [basePair,midFamily]; push_cast; ring
  unfold predPair
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
  rw [←mul_assoc, hbase k t]; ring

def polarTrace (l r : Label) (i j : ℕ) (wt : Weight) (θ T : ℝ) : ℝ :=
  let g := FortyBoxMellin.marked l (i+1) θ
  let h := FortyBoxMellin.marked r (j+1) θ
  4*FortyBoxTrace.BHB.S2 (midFamily g h).toTrace wt.h θ T-
    FortyBoxTrace.BHB.S2 g.toTrace wt.h θ T-FortyBoxTrace.BHB.S2 h.toTrace wt.h θ T

def markedTraceLimit (l r : Label) (i j : ℕ) (wt : Weight) (θ ρ : ℝ) : ℝ :=
  (gammaLead l r i j θ ρ wt+gammaLead r l j i θ ρ wt-
    DDc radius (polarLead l r i j θ wt)/(π:ℂ)).re
end FortyBoxGram.Physical
end
