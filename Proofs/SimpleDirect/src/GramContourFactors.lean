/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramUniformCross
import GramComplexCross

open MeasureTheory Filter Topology Complex BHB.MTP Distinct67
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

theorem norm_scaled (L : ℝ) (hL : 0 < L) (z : ℂ) : ‖z/(L:ℂ)‖ = ‖z‖/L := by
  rw [norm_div,Complex.norm_of_nonneg hL.le]

theorem scaled_cross_bounded (rh : RiemannHypothesis) (i j : ℕ) {θ ρ : ℝ} (hθ : 0 < θ)
    (ht : θ ≤ 1) (hρ : 0 < ρ) (hρl : ρ*θ ≤ 1/100) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ T : ℝ in atTop, ∀ e α ν β w : ℂ, ‖e‖ ≤ 6*ρ →
      ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ → ∀ l r : Label,
      ‖(Real.log T:ℂ)*scaledCross l r i j θ T e α ν β w‖ ≤ K := by
  obtain ⟨C,Y,hC,h⟩ := uniform_crossSS rh i j
  refine ⟨C/θ,div_nonneg hC hθ.le,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (1/θ),
    (tendsto_rpow_atTop hθ).eventually_ge_atTop Y] with T hT hlarge hY
  intro e α ν β w he hα hν hβ hw l r
  let L := Real.log T
  have hl : 0 < L := Real.log_pos hT
  have hlog : Real.log (BHB.ymol θ T)=θ*L := Real.log_rpow (zero_lt_one.trans hT) θ
  have hly : 1 ≤ Real.log (BHB.ymol θ T) := by rw [hlog,mul_comm]; exact (div_le_iff₀ hθ).mp hlarge
  have hs : ρ/L*Real.log (BHB.ymol θ T) ≤ 1/100 := by rwa [hlog,show ρ/L*(θ*L)=ρ*θ by field_simp [hl.ne']]
  have nh (z : ℂ) (c : ℝ) (hz : ‖z‖ ≤ c) : ‖z/(L:ℂ)‖ ≤ c/L := by
    rw [norm_scaled _ hl]; exact div_le_div_of_nonneg_right hz hl.le
  have H := h hθ ht hT hY hly (div_pos hρ hl) hs (e/L) (α/L) (ν/L) (β/L) (w/L)
    ((nh _ _ he).trans_eq (by ring)) (nh _ _ hα) (nh _ _ hν) (nh _ _ hβ) (nh _ _ hw) l r
  rw [norm_mul,Complex.norm_of_nonneg hl.le]
  refine (mul_le_mul_of_nonneg_left H hl.le).trans_eq ?_
  rw [hlog]; field_simp [hl.ne',hθ.ne']

theorem scaled_Zl (L e α ν β : ℂ) (hL : L ≠ 0) :
    Zl (e/L) (α/L) (ν/L) (β/L) / L^2 = Zl e α ν β := by
  simp only [Zl,←add_div,mul_div_mul_comm,div_div,←mul_assoc]
  by_cases h : e * (e+α) * (e+ν+β) = 0
  · simp only [mul_eq_zero] at h
    rcases h with (h|h)|h <;> simp [h]
  · field_simp [hL,h] <;> ring

def scaledZ (T : ℝ) (e α ν β : ℂ) : ℂ :=
  let L := (Real.log T : ℂ)
  Zsh (α/L) (ν/L) (β/L) (1+e/L) / L^2

theorem scaled_Z_uniform {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ e α ν β : ℂ,
      4*ρ ≤ ‖e‖ → ‖e‖ ≤ 6*ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
      ‖scaledZ T e α ν β-Zl e α ν β‖ ≤ C/Real.log T := by
  obtain ⟨C,δ,hδ,h⟩ := Zsh_near
  refine ⟨|C|/ρ,div_nonneg (abs_nonneg _) hρ.le,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (ρ/δ)] with T hT hbig
  let L := Real.log T
  have hp : 0 < L := Real.log_pos hT
  have hpc : (L:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hb : ρ/L ≤ δ := (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using (div_le_iff₀ hδ).mp hbig)
  intro e α ν β he h6 hα hν hβ
  have nh (z : ℂ) (c : ℝ) (hz : ‖z‖ ≤ c) : ‖z/(L:ℂ)‖ ≤ c/L := by
    rw [norm_scaled _ hp]; exact div_le_div_of_nonneg_right hz hp.le
  have h4 : 4*(ρ/L) ≤ ‖e/(L:ℂ)‖ := by rw [norm_scaled _ hp,←mul_div_assoc]; exact div_le_div_of_nonneg_right he hp.le
  have HH := h (ρ/L) (div_pos hρ hp) hb (e/L) (α/L) (ν/L) (β/L) h4
    ((nh _ _ h6).trans_eq (by ring)) (nh _ _ hα) (nh _ _ hν) (nh _ _ hβ)
  rw [←scaled_Zl (L:ℂ) e α ν β hpc, scaledZ,←sub_div,norm_div,norm_pow,Complex.norm_of_nonneg hp.le]
  refine (div_le_div_of_nonneg_right HH (sq_nonneg L)).trans ?_
  calc C/(ρ/L)/L^2 = (C/ρ)/L := by field_simp [hp.ne',hρ.ne']
       _ ≤ _ := by gcongr; exact le_abs_self _
end FortyBoxGram.Physical
end
