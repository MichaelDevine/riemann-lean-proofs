/- Michael Devine <mike@circumjovial.com> · https://circumjovial.com
   Physical marked detector against a finite-order prime kernel under RH.
   Mixed trace derived from Knausgård's Apache-2.0 localized proof. -/
import MarkedMixedTraceTransport
import MixedMarkedLimit

noncomputable section
open MeasureTheory Filter Topology Distinct67 Distinct67.WPD Distinct67.WPB.MB Distinct67.WPD.MMAux
open scoped BigOperators

boxmixed_theorem Distinct67.WPD.Asm.Bmol_smul := fun g P c θ T s => by
  unfold FortyBoxMixed.Distinct67.Bmol FortyBoxMixed.LowBand.BmolP
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [FortyBoxMixed.LowBand.bcoefP, LowBand.bcoefP, Polynomial.eval_mul, Polynomial.eval_C]
  push_cast
  ring

boxmixed_theorem Distinct67.WPD.Asm.molCoef_smul := fun g P c θ T k => by
  change Distinct67.WPD.molCoef (Polynomial.C c * P) θ T k * g.w (Real.log T) k =
    c * (Distinct67.WPD.molCoef P θ T k * g.w (Real.log T) k)
  rw [Distinct67.WPD.Asm.molCoef_smul, mul_assoc]

#boxmixed_transport Distinct67.WPD.XuAux.momentLimit_of_condN

namespace FortyBoxMarked.Mixed

def physicalFamily (l : Label) : FortyBoxMixed.Family where
  w L k := if |l.weight L k| ≤ 1 then l.weight L k else 0
  bounded := by intro L k; split_ifs with h; exact h; norm_num

theorem physical_weight (l : Label) {θ T : ℝ} (hθ : θ ≤ 1) (hT : 1 < T)
    {k : ℕ} (hk : k ∈ BHB.Krange θ T) :
    (physicalFamily l).w (Real.log T) k = l.weight (Real.log T) k := by
  have hk1 := BHB.Red.one_le_of_mem_Krange hk
  have hT0 : 0 < T := by linarith
  have hL := Real.log_pos hT
  have hc : Real.log k / Real.log T ≤ θ := by
    rw [div_le_iff₀ hL, ← Real.log_rpow hT0]
    exact Real.log_le_log (by exact_mod_cast hk1 : (0 : ℝ) < k) (BHB.Red.le_of_mem_Krange hT0.le hk)
  obtain ⟨h0,h1⟩ := l.weight_unit hL hk1 hc hθ
  simp [physicalFamily, abs_of_nonneg h0, h1]

theorem coefficients (l : Label) (P : Polynomial ℝ) {θ T : ℝ}
    (hθ : 0 < θ) (ht : θ ≤ 1) (hT : 1 < T) :
    FortyBoxMixed.Distinct67.WPD.molCoef (physicalFamily l) P θ T = markedCoeff l P θ T := by
  funext k
  change Distinct67.WPD.molCoef P θ T k * (physicalFamily l).w (Real.log T) k = Distinct67.WPD.molCoef P θ T k * l.weight (Real.log T) k
  by_cases hk : k ∈ BHB.Krange θ T
  · rw [physical_weight l ht hT hk]
  · rw [Asm.molCoef_eq_zero P hθ hT hk, zero_mul, zero_mul]

def physicalDetector (l : Label) (P : Polynomial ℝ) (θ T : ℝ) (s : ℂ) : ℂ :=
  deriv riemannZeta s * (∑ k ∈ BHB.Krange θ T,
    ((LowBand.bcoefP (fun x => P.eval x) θ T k * l.weight (Real.log T) k : ℝ) : ℂ) *
      (k : ℂ) ^ (-s)) / (Real.log T : ℂ)

theorem detector_at (l : Label) (P : Polynomial ℝ) {θ T : ℝ} (ht : θ ≤ 1) (hT : 1 < T) (s : ℂ) :
    FortyBoxMixed.Distinct67.detector (physicalFamily l) P θ T s = physicalDetector l P θ T s := by
  unfold FortyBoxMixed.Distinct67.detector FortyBoxMixed.Distinct67.Bmol
    FortyBoxMixed.LowBand.BmolP FortyBoxMixed.LowBand.bcoefP physicalDetector
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  rw [physical_weight l ht hT hk]

theorem vanishes_on_repeats (l : Label) (P : Polynomial ℝ) (θ T : ℝ)
    (z : Zeta23.zetaZeroConfig.carrier) (hm : Zeta23.zeroMult z ≠ 1) :
    physicalDetector l P θ T z = 0 := by
  simp [physicalDetector, BHB.Red.deriv_zeta_eq_zero_of_mult_ne_one z hm]

theorem physicalMoment (rh : RiemannHypothesis) (w : BHB.Weight) (l : Label)
    (P : Polynomial ℝ) (hp : P.eval 0 = 0) {θ h : ℝ}
    (hθ : 0 < θ) (ht : θ < 1/2) (hh : 0 < h) (hh1 : h < 1)
    (R : ℕ) (M : ℝ) (d : ℕ) (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hs : FnSymm K)
    (ha : ∀ᶠ T : ℝ in atTop, Distinct67.WPD.CondN h R M T (Distinct67.WPD.kernCoef d K T)) :
    MomentLimit w.toHeightWeight
      (fun T z => (FortyBoxMixed.Distinct67.detector (physicalFamily l) P θ T z *
        star (Distinct67.WPD.Xpoly (Distinct67.WPD.kernCoef d K T) z)).re)
      ((d.factorial : ℝ)⁻¹ * ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
        ∫ x in Set.Ici (0 : Fin (d+r) → ℝ), weightedGr l P θ K r x) := by
  apply FortyBoxMixed.Distinct67.WPD.XuAux.momentLimit_of_condN (physicalFamily l) rh w P hp hθ ht hh hh1 R M
    (fun T => Distinct67.WPD.kernCoef d K T) ha
  refine (marked_limit l P hp hθ d K hK hs).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  rw [coefficients l P hθ (by linarith) hT]

#print axioms physicalMoment
end FortyBoxMarked.Mixed
end
