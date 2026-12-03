/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramDensityBound
import GramSquareDominated
import GramSquareScaling
import GramCrossContinuity

open MeasureTheory Filter Topology Complex BHB BHB.MTP Distinct67
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def rawDensity (l r : Label) (i j : ℕ) (wt : Weight) (θ T : ℝ) (α ν β w e : ℂ) : ℂ :=
  Ht wt.h (1+e)*(((T/(2*π):ℝ):ℂ)^e)*Zsh α ν β (1+e)*
    crossSS (FortyBoxMellin.marked l (i+1) θ) (FortyBoxMellin.marked r (j+1) θ) (ymol θ T) e α ν β w

def crossJJ (l r : Label) (i j : ℕ) (wt : Weight) (θ T : ℝ) (α ν β w : ℂ) : ℂ :=
  (2*π*I)⁻¹ * sqInt (4*rhoT T) (rawDensity l r i j wt θ T α ν β w)

theorem density_unscale (l r : Label) (i j : ℕ) (wt : Weight) {θ T : ℝ} (hT : 1<T)
    (α ν β w z : ℂ) :
    let L := Real.log T
    density l r i j wt θ T z α ν β w =
      ((L:ℂ)⁻¹)*rawDensity l r i j wt θ T (α/L) (ν/L) (β/L) (w/L) (z/L) := by
  dsimp only [density,scaledCross,scaledZ,rawDensity]
  have h : (Real.log T : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hT).ne'
  field_simp [h] <;> ring

theorem square_mem_scaled {r L : ℝ} (hl : 0<L) {z : ℂ} (hz : z ∈ sqBdy r) :
    z/(L:ℂ) ∈ sqBdy (r/L) := by
  change max |(z/(L:ℂ)).re| |(z/(L:ℂ)).im|=r/L
  rw [Complex.div_ofReal_re,Complex.div_ofReal_im,abs_div,abs_div,abs_of_pos hl,max_div_div_right (le_of_lt hl)]
  rw [show max |z.re| |z.im| = r from hz]

theorem density_continuous (rh : RiemannHypothesis) (l r : Label) (i j : ℕ) (wt : Weight)
    (θ : ℝ) (α ν β w : ℂ) (ha : ‖α‖ ≤ radius) (hn : ‖ν‖ ≤ radius)
    (hb : ‖β‖ ≤ radius) (hw : ‖w‖ ≤ radius) :
    ∀ᶠ T : ℝ in atTop, ContinuousOn (fun z => density l r i j wt θ T z α ν β w) (sqBdy (4*radius)) := by
  obtain ⟨N,h⟩ := continuousOn_cross_integrand (FortyBoxMellin.marked l (i+1) θ)
    (FortyBoxMellin.marked r (j+1) θ) rh wt θ
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (1:ℝ)] with T hN hT
  let L := Real.log T
  have hL : 0 < L := Real.log_pos hT
  have nh (z : ℂ) (hz : ‖z‖ ≤ radius) : ‖z/(L:ℂ)‖ ≤ rhoT T := by
    rw [norm_scaled _ hL,←radius_at]; exact div_le_div_of_nonneg_right hz hL.le
  have H : ContinuousOn (rawDensity l r i j wt θ T (α/L) (ν/L) (β/L) (w/L)) (sqBdy (4*rhoT T)) :=
    h T hN _ _ _ _ (nh _ ha) (nh _ hn) (nh _ hb) (nh _ hw)
  have maps : Set.MapsTo (fun z : ℂ => z/(L:ℂ)) (sqBdy (4*radius)) (sqBdy (4*rhoT T)) := by
    intro z hz
    rw [←radius_at,←mul_div_assoc]; exact square_mem_scaled hL hz
  exact (continuousOn_const.mul (H.comp (by fun_prop) maps)).congr (fun z _ =>
    density_unscale l r i j wt hT α ν β w z)

theorem scaled_crossJJ (l r : Label) (i j : ℕ) (wt : Weight) {θ T : ℝ} (hT : 1<T)
    (α ν β w : ℂ) :
    let L := Real.log T
    crossJJ l r i j wt θ T (α/L) (ν/L) (β/L) (w/L) =
      (2*π*I)⁻¹ * sqInt (4*radius) (fun z => density l r i j wt θ T z α ν β w) := by
  let L := Real.log T
  dsimp only [crossJJ]
  congr 1
  rw [show 4*rhoT T = L⁻¹*(4*radius) by rw [←radius_at]; dsimp [L]; ring,
      scaled_square]
  apply sqInt_congr (by norm_num [radius])
  intro z _
  rw [density_unscale l r i j wt hT,ofReal_inv]
  simp only [div_eq_inv_mul,L]

def jjLimit (l r : Label) (i j : ℕ) (θ : ℝ) (wt : Weight) (α ν β w : ℂ) : ℂ :=
  (2*π*I)⁻¹ * sqInt (4*radius) (fun e =>
    ((wt.kap1:ℂ)*exp e)*Zl e α ν β * crossLimitC l r i j θ e α ν β w)

theorem marked_JJ_tendsto (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) (wt : Weight) {θ : ℝ} (hθ : 0<θ) (ht : θ ≤ 1/2)
    (α ν β w : ℂ) (ha : ‖α‖ ≤ radius) (hn : ‖ν‖ ≤ radius) (hb : ‖β‖ ≤ radius) (hw : ‖w‖ ≤ radius) :
    Tendsto (fun T : ℝ => let L := (Real.log T:ℂ); crossJJ l r i j wt θ T (α/L) (ν/L) (β/L) (w/L)) atTop
      (nhds (jjLimit l r i j θ wt α ν β w)) := by
  obtain ⟨K,_,hK⟩ := density_bounded rh i j wt hθ ht
  have he {z : ℂ} (hz : z ∈ sqBdy (4*radius)) : ‖z‖ ≤ 6*radius := by
    exact (norm_le_of_mem_sqBdy hz).trans_eq (by ring)
  have normH : ∀ᶠ T : ℝ in atTop, ∀ z ∈ sqBdy (4*radius), ‖density l r i j wt θ T z α ν β w‖ ≤ K := by
    filter_upwards [hK] with T h z hz
    exact h z α ν β w (norm_ge_of_mem_sqBdy hz) (he hz) ha hn hb hw l r
  have HH := square_dominated (by norm_num [radius] : 0 ≤ 4*radius)
    (density_continuous rh l r i j wt θ α ν β w ha hn hb hw) normH (fun z hz =>
       density_limit rh l r hl hr i j wt hθ ht z α ν β w (norm_ge_of_mem_sqBdy hz) (he hz) ha hn hb hw)
  apply (HH.const_mul ((2*π*I)⁻¹)).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  exact (scaled_crossJJ l r i j wt hT α ν β w).symm
end FortyBoxGram.Physical
end
