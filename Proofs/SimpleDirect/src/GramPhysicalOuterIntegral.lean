/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramMaskedAverage
import GramTupleCutoff
import LocalisedPublic

open MeasureTheory BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
open Classical
namespace FortyBoxGram

def residualOuter (y : ℝ) (D X Y : ℕ) (S : Finset ℕ) (e α ν β : ℂ) (A Q : ℝ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 (⌊y⌋₊/D), (if avoids S m then commonWeight e α ν β m else 0) *
    ((if D*m*X ≤ ⌊y⌋₊ then A (Real.log (y/((D*m*X:ℕ):ℝ))) else 0)*
     (if D*m*Y ≤ ⌊y⌋₊ then Q (Real.log (y/((D*m*Y:ℕ):ℝ))) else 0))

def endpointIntegral (y : ℝ) (D X Y : ℕ) (A Q : ℝ → ℂ) : ℂ :=
  let la := endpoint y (D*X)
  let lq := endpoint y (D*Y)
  ∫ v in (0:ℝ)..max 0 (min la lq), A (la-v)*Q (lq-v)

/-- Directly at the public AAm/QQm rather than at arbitrary profile
hypotheses. Uniform in both physical sharp cuts and over the prime mask;
no restriction is needed on the sizes of the three prescribed products. -/
theorem physical_residual_integral :
    ∃ C K M : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 0 ≤ M ∧ ∀ {y ρ : ℝ}, 0 < y → 1 ≤ Real.log y →
    0 < ρ → ρ*Real.log y ≤ 1/100 →
    ∀ e α ν β w : ℂ, ‖e‖ ≤ 6*ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ → ‖w‖ ≤ ρ →
    ∀ D X Y : ℕ, 0 < D → 0 < X → 0 < Y → ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    ∀ g h : Distinct67.WPC.Tap,
    let l := Real.log y
    let A := Distinct67.WPC.BHB.MTP.AAm g l (e+w)
    let Q := Distinct67.WPC.BHB.MTP.QQm h l e α ν β w
    ‖residualOuter y D X Y S e α ν β A Q-endpointIntegral y D X Y A Q‖ ≤
      C/l^2+(K/l^2)*(M+l)*(∑ p ∈ S, 1/((p:ℝ)-1)) := by
  obtain ⟨C,K,M,hC,hK,hM,h⟩ := masked_two_shift_outer
  refine ⟨C,K,M,hC,hK,hM,?_⟩
  intro y ρ hy hl hρ hρl e α ν β w he hα hν hβ hw D X Y hD hX hY S hS g h'
  let l := Real.log y
  let la := endpoint y (D*X)
  let lq := endpoint y (D*Y)
  let V := min la lq
  let A := Distinct67.WPC.BHB.MTP.AAm g l (e+w)
  let Q := Distinct67.WPC.BHB.MTP.QQm h' l e α ν β w
  let G := fun v : ℝ => A (la-v)*Q (lq-v)
  let rhs := C/l^2+(K/l^2)*(M+l)*(∑ p ∈ S, 1/((p:ℝ)-1))
  have hupper {n : ℕ} (hn : 0 < n) : endpoint y n ≤ l := by
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    exact Real.log_le_log (div_pos hy hp) (div_le_self hy.le (by exact_mod_cast hn))
  have hl0 : 0 < l := by dsimp [l]; linarith
  have hlam : ‖e+w‖*l ≤ 1 := by
    calc _ ≤ (7*ρ)*l := mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith)) hl0.le
         _ ≤ 1 := by dsimp only [l]; linarith only [hρl]
  have hres : residualOuter y D X Y S e α ν β A Q =
      ∑ m ∈ Finset.Icc 1 ⌊Real.exp V⌋₊, if avoids S m then
        commonWeight e α ν β m*G (Real.log m) else 0 := by
    unfold residualOuter
    rw [residual_two_cuts y hy D X Y hD hX hY]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : avoids S m <;> simp [hm,G,la,lq]
  change ‖residualOuter y D X Y S e α ν β A Q - (∫ v in (0:ℝ)..max 0 V, G v)‖ ≤ rhs
  rw [hres]
  by_cases hv : 0 ≤ V
  · rw [max_eq_right hv]
    exact h hl hρ hρl e α ν β he hα hν hβ la lq
      ⟨hv.trans (min_le_left _ _),hupper (Nat.mul_pos hD hX)⟩
      ⟨hv.trans (min_le_right _ _),hupper (Nat.mul_pos hD hY)⟩ A Q
      (Distinct67.WPC.BHB.MTP.contDiff_AAm g _ _) (Distinct67.WPC.BHB.MTP.contDiff_QQm h' _ _ _ _ _ _)
      (fun x hx => ⟨Distinct67.WPC.BHB.MTP.norm_AAm_le g hl hlam hx,
        Distinct67.WPC.BHB.MTP.norm_deriv_AAm_le g hl hlam hx⟩)
      (fun x hx => ⟨Distinct67.WPC.BHB.MTP.norm_QQm_le h' hl hρ hρl he hα hν hβ hw hx,
        Distinct67.WPC.BHB.MTP.norm_deriv_QQm_le h' hl hρ hρl he hα hν hβ hw hx⟩) S hS
  · have hv' : V < 0 := lt_of_not_ge hv
    have hfloor : ⌊Real.exp V⌋₊ = 0 := Nat.floor_eq_zero.mpr (by simpa using Real.exp_lt_exp.mpr hv')
    have hsum : 0 ≤ ∑ p ∈ S, 1/((p:ℝ)-1) := Finset.sum_nonneg fun p hp =>
      one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast (hS p hp).one_le))
    have hr : 0 ≤ rhs := by dsimp only [rhs]; positivity
    simpa [max_eq_left hv'.le,hfloor] using hr

end FortyBoxGram
end
