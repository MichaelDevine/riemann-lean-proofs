/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   First moment over the zeros of `ζ′(ρ) X(ρ)` for a Dirichlet polynomial `X` with arbitrary
   bounded coefficients of length below one half, under RH.
   The public reductions `S1_reduction` and `Lin1_sub_Main1` of the Bui-Heath-Brown argument use
   the mollifier coefficients only through the bound `|b| ≤ 1`. The archive's coefficient
   transport (after K. M. Knausgård, Apache-2.0) re-checks their proofs for an arbitrary bounded
   coefficient family. Result: the zero sum of `ζ′(ρ) X(ρ)` equals the arithmetic main term
   `Main1` up to `o(T log² T)`, and if `Main1` is `o(T log² T)` the mean of `ζ′ X / log T` over
   the zeros tends to zero. Nothing here evaluates `Main1`. -/
import GramPrimeReduction
import ShortForwardReduction

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

#boxcoef_transport BHB.Red.summable_S1
#boxcoef_transport BHB.S1_reduction
#boxcoef_transport BHB.Lin1_sub_Main1
#boxcoef_transport BHB.MT.Main1_eq_ofReal

noncomputable section
open MeasureTheory Filter Topology Distinct67
open scoped BigOperators
namespace Frontier580

/-- The field `ζ′(z) X(z) / log T`, where `X` is the Dirichlet polynomial of the bounded
coefficient family `g` on `k ≤ T^θ`. -/
def firstField (g : FortyBoxTrace.Family) (θ : ℝ) : ℝ → ℂ → ℂ := fun T z =>
  deriv riemannZeta z * FortyBoxTrace.BHB.Bmol g θ T z / (Real.log T : ℂ)

/-- The first moment of `ζ′ X / log T` over the zeros is `Main1 / log T` up to `ε T log T`. -/
theorem first_moment (rh : RiemannHypothesis) (w : BHB.Weight) (g : FortyBoxTrace.Family) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℂ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) * firstField g θ T z) v ∧
      ‖v - FortyBoxTrace.BHB.Main1 g w.h θ T / (Real.log T : ℂ)‖ ≤ ε * TMA.Dsc T := by
  intro ε hε
  have hπ : 0 < Real.pi := Real.pi_pos
  obtain ⟨T1, h1⟩ := FortyBoxTrace.BHB.S1_reduction g rh w hθ hθ' (ε / (4 * Real.pi)) (by positivity)
  obtain ⟨T2, h2⟩ := FortyBoxTrace.BHB.Lin1_sub_Main1 g w hθ hθ' (ε / (4 * Real.pi)) (by positivity)
  filter_upwards [eventually_ge_atTop T1, eventually_ge_atTop T2, eventually_ge_atTop (3 : ℝ)]
    with T hT1 hT2 hT3
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hsum := FortyBoxTrace.BHB.Red.summable_S1 g rh w hθ (by linarith : (2 : ℝ) ≤ T)
  refine ⟨FortyBoxTrace.BHB.S1 g w.h θ T / (Real.log T : ℂ), ?_, ?_⟩
  · have h := hsum.hasSum.div_const (Real.log T : ℂ)
    refine h.congr_fun fun z => ?_
    simp only [firstField, TMA.cw]
    push_cast
    ring
  · have e : FortyBoxTrace.BHB.S1 g w.h θ T / (Real.log T : ℂ) -
        FortyBoxTrace.BHB.Main1 g w.h θ T / (Real.log T : ℂ) =
        ((FortyBoxTrace.BHB.S1 g w.h θ T - FortyBoxTrace.BHB.Lin1 g w.h θ T) +
          (FortyBoxTrace.BHB.Lin1 g w.h θ T - FortyBoxTrace.BHB.Main1 g w.h θ T)) / (Real.log T : ℂ) := by
      ring
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, div_le_iff₀ hL]
    calc ‖(FortyBoxTrace.BHB.S1 g w.h θ T - FortyBoxTrace.BHB.Lin1 g w.h θ T) +
          (FortyBoxTrace.BHB.Lin1 g w.h θ T - FortyBoxTrace.BHB.Main1 g w.h θ T)‖
        ≤ ‖FortyBoxTrace.BHB.S1 g w.h θ T - FortyBoxTrace.BHB.Lin1 g w.h θ T‖ +
          ‖FortyBoxTrace.BHB.Lin1 g w.h θ T - FortyBoxTrace.BHB.Main1 g w.h θ T‖ := norm_add_le _ _
      _ ≤ ε / (4 * Real.pi) * T * Real.log T ^ 2 + ε / (4 * Real.pi) * T * Real.log T ^ 2 :=
        add_le_add (h1 T hT1) (h2 T hT2)
      _ = ε * TMA.Dsc T * Real.log T := by
        unfold TMA.Dsc; field_simp; ring

/-- If the arithmetic main term of a bounded coefficient family is `o(T log² T)`, the mean of the
real part of `ζ′ X / log T` over the zeros tends to zero. -/
theorem first_moment_zero (rh : RiemannHypothesis) (w : BHB.Weight) (g : FortyBoxTrace.Family)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (hmain : ∀ η > 0, ∀ᶠ T : ℝ in atTop,
      ‖FortyBoxTrace.BHB.Main1 g w.h θ T‖ ≤ η * T * Real.log T ^ 2) :
    MomentLimit w.toHeightWeight (fun T z => (firstField g θ T z).re) 0 := by
  intro ε hε
  have hπ : 0 < Real.pi := Real.pi_pos
  filter_upwards [first_moment rh w g hθ hθ' (ε / 2) (half_pos hε),
    hmain (ε / (4 * Real.pi)) (by positivity), eventually_ge_atTop (3 : ℝ)] with T ⟨v, hv, hb⟩ hm hT
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  refine ⟨v.re, ?_, ?_⟩
  · refine (Complex.hasSum_re hv).congr_fun fun z => ?_
    rw [Complex.re_ofReal_mul]
  · rw [mul_zero, zero_mul, sub_zero]
    have hM : ‖FortyBoxTrace.BHB.Main1 g w.h θ T / (Real.log T : ℂ)‖ ≤ ε / 2 * TMA.Dsc T := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, div_le_iff₀ hL]
      refine hm.trans (le_of_eq ?_)
      unfold TMA.Dsc; field_simp; ring
    calc |v.re| ≤ ‖v‖ := Complex.abs_re_le_norm v
      _ = ‖(v - FortyBoxTrace.BHB.Main1 g w.h θ T / (Real.log T : ℂ)) +
            FortyBoxTrace.BHB.Main1 g w.h θ T / (Real.log T : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - FortyBoxTrace.BHB.Main1 g w.h θ T / (Real.log T : ℂ)‖ +
            ‖FortyBoxTrace.BHB.Main1 g w.h θ T / (Real.log T : ℂ)‖ := norm_add_le _ _
      _ ≤ ε / 2 * TMA.Dsc T + ε / 2 * TMA.Dsc T := add_le_add hb hM
      _ = ε * TMA.Dsc T := by ring

#print axioms FortyBoxTrace.BHB.S1_reduction
#print axioms FortyBoxTrace.BHB.Lin1_sub_Main1
#print axioms first_moment
#print axioms first_moment_zero
end Frontier580
end
