/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramMarkedProductError
import GramPhysicalTransfer
import GramCrossDiagonal

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
open Complex BHB.MTP
noncomputable section
namespace FortyBoxGram
open FortyBoxMarked Native

theorem cut_physical (l : Label) (j : ℕ) {θ T : ℝ} (hθ : 0 < θ) (ht : θ≤1)
    (hT : 1 < T) (C : ℕ → ℂ) (n : ℕ) (hn : 0 < n) :
    let y := BHB.ymol θ T
    coprimeSum ⌊y/n⌋₊ n C (fun k => ((FortyBoxMellin.marked l (j+1) θ).taper y k:ℂ)) =
      cutSum y C (fun k => monoTaper j y k*(l.weight (Real.log T) k:ℂ)) n := by
  let y := BHB.ymol θ T
  dsimp only
  unfold cutSum coprimeSum
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨ha1,haN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  rw [Nat.floor_div_natCast] at haN
  have hk : n*a ∈ BHB.Krange θ T := Finset.mem_Icc.mpr ⟨Nat.mul_pos hn ha1,
    (Nat.mul_le_mul_left n haN).trans (Nat.mul_div_le _ _)⟩
  dsimp only
  rw [true_taper l (j+1) hθ ht hT hk,Complex.ofReal_mul] <;> rfl

theorem actual_SS_replacement (hRH : RiemannHypothesis) (i j : ℕ) :
    ∃ C Y : ℝ, 0≤C ∧ ∀ {θ T ρ : ℝ}, 0 < θ → θ≤1 → 1 < T → Y≤BHB.ymol θ T →
      1≤Real.log (BHB.ymol θ T) → 0 < ρ → ρ*Real.log (BHB.ymol θ T)≤1/100 →
      ∀ (e α ν β w : ℂ), ‖e‖≤6*ρ → ‖α‖≤ρ → ‖ν‖≤ρ → ‖β‖≤ρ → ‖w‖≤ρ →
      ∀ l r : Label,
      let y := BHB.ymol θ T
      let L := Real.log T
      let A := markProfile l y L (phaseCoeff (aWeight (e+w))) (baseA i y (e+w))
      let Q := markProfile r y L (phaseCoeff (qWeight (taup e α ν β w))) (baseQ j y e α ν β w)
      ‖crossSS (FortyBoxMellin.marked l (i+1) θ) (FortyBoxMellin.marked r (j+1) θ) y e α ν β w -
        (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n:ℂ)^2*psiN e α ν β n*(A n*Q n))‖≤C/Real.log y^2 := by
  obtain ⟨C,Y,hC,h⟩ := marked_diagonal_replacement hRH i j
  refine ⟨C,Y,hC,?_⟩
  intro θ T ρ hθ ht hT hY hy hρ hρl e α ν β w he hα hν hβ hw l r
  have ht0 : 0 < T := by linarith
  have hlog : Real.log (BHB.ymol θ T)≤Real.log T := by
    rw [BHB.ymol,Real.log_rpow ht0]
    exact mul_le_of_le_one_left (Real.log_pos hT).le ht
  dsimp only
  rw [crossSS_diag,←Finset.sum_sub_distrib]
  apply le_trans (le_of_eq (congrArg norm (Finset.sum_congr rfl (fun n hn => ?_))))
    (h hY hy hlog hρ hρl e α ν β w he hα hν hβ hw l r)
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [aam_as_sum,qqm_as_sum,cut_physical l i hθ ht hT _ n hn0,cut_physical r j hθ ht hT _ n hn0]
  ring

end FortyBoxGram
end
