/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramLabelShape

open MeasureTheory Filter Topology Complex BHB.MTP Distinct67
open scoped BigOperators Nat Real
open Classical
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def crossLimit (l r : Label) (i j : ℕ) (θ : ℝ) (e α ν β w : ℂ) (proj : ℂ →L[ℝ] ℝ) : ℝ :=
  ∑ t : LabelPattern l r, shapeLimit (labelDegree l r t) (Pattern.leftSet t) (Pattern.rightSet t)
    i j θ e α ν β w proj

def scaledCross (l r : Label) (i j : ℕ) (θ T : ℝ) (e α ν β w : ℂ) : ℂ :=
  let L := Real.log T
  crossSS (FortyBoxMellin.marked l (i+1) θ) (FortyBoxMellin.marked r (j+1) θ) (BHB.ymol θ T)
    (e/L) (α/L) (ν/L) (β/L) (w/L)

def scaledMasked (l r : Label) (i j : ℕ) (θ T : ℝ) (e α ν β w : ℂ) : ℂ :=
  let L := Real.log T
  maskedSS l r i j (BHB.ymol θ T) L (e/L) (α/L) (ν/L) (β/L) (w/L)

theorem scaledMasked_shapes (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r) (i j : ℕ)
    (θ T : ℝ) (e α ν β w : ℂ) :
    scaledMasked l r i j θ T e α ν β w =
      ∑ t : LabelPattern l r, summedProfile maskedTerm (labelDegree l r t) (Pattern.leftSet t)
        (Pattern.rightSet t) i j θ T e α ν β w :=
  jointValue_shapes l r hl hr T θ _

theorem actual_mask_error_tendsto (rh : RiemannHypothesis) (l r : Label) (i j : ℕ)
    {θ ρ : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) (hρ : 0 < ρ) (hρl : ρ*θ ≤ 1/100)
    (e α ν β w : ℂ) (he : ‖e‖ ≤ 6*ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ)
    (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) :
    Tendsto (fun T : ℝ => (Real.log T:ℂ)*(scaledCross l r i j θ T e α ν β w-
      scaledMasked l r i j θ T e α ν β w)) atTop (nhds 0) := by
  obtain ⟨C,Y,hC,h⟩ := actual_SS_masked rh i j
  have hinn : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (nhds 0) := Real.tendsto_log_atTop.inv_tendsto_atTop
  have hb : Tendsto (fun T : ℝ => (C/θ^2)/Real.log T) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hinn.const_mul (C*(θ^2)⁻¹)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (1/θ),
    (tendsto_rpow_atTop hθ).eventually_ge_atTop Y] with T hT hlarge hY
  let L := Real.log T
  have hl : 0 < L := Real.log_pos hT
  have hlog : Real.log (BHB.ymol θ T)=θ*L := Real.log_rpow (zero_lt_one.trans hT) θ
  have hly : 1 ≤ Real.log (BHB.ymol θ T) := by rw [hlog,mul_comm]; exact (div_le_iff₀ hθ).mp hlarge
  have hs : ρ/L*Real.log (BHB.ymol θ T) ≤ 1/100 := by rwa [hlog,show ρ/L*(θ*L)=ρ*θ by field_simp [hl.ne']]
  have nh (z : ℂ) (c : ℝ) (hz : ‖z‖ ≤ c) : ‖z/(L:ℂ)‖ ≤ c/L := by
    rw [norm_div,Complex.norm_of_nonneg hl.le]; exact div_le_div_of_nonneg_right hz hl.le
  have H := h hθ ht hT hY hly (div_pos hρ hl) hs (e/L) (α/L) (ν/L) (β/L) (w/L)
    ((nh _ _ he).trans_eq (by ring)) (nh _ _ hα) (nh _ _ hν) (nh _ _ hβ) (nh _ _ hw) l r
  rw [norm_mul,Complex.norm_of_nonneg hl.le]
  refine (mul_le_mul_of_nonneg_left H hl.le).trans_eq ?_
  rw [hlog]; dsimp only [L]; field_simp [hθ.ne',(Real.log_pos hT).ne']

/-- RH-only arithmetic asymptotic for the actual physical five-shift
Ramanujan diagonal at any two marked monomials. The leading coefficient
is the full finite partial-matching sum of explicit continuum integrals.
The statement includes either projection, equal-degree slots, the empty
label, unequal lengths of the two slots, and every point on the collar. -/
theorem marked_crossSS_tendsto (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) {θ ρ : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) (hρ : 0 < ρ) (hρl : ρ*θ ≤ 1/100)
    (e α ν β w : ℂ) (he : ‖e‖ ≤ 6*ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ)
    (hβ : ‖β‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) (proj : ℂ →L[ℝ] ℝ) :
    Tendsto (fun T : ℝ => proj ((Real.log T:ℂ)*scaledCross l r i j θ T e α ν β w)) atTop
      (nhds (crossLimit l r i j θ e α ν β w proj)) := by
  let G := fun T : ℝ => (Real.log T:ℂ)*scaledMasked l r i j θ T e α ν β w
  have hg : Tendsto (fun T => proj (G T)) atTop (nhds (crossLimit l r i j θ e α ν β w proj)) := by
    have hh (t : LabelPattern l r) := actual_shape_limit hθ ht hρ hρl (labelDegree l r t)
      (Pattern.leftSet t) (Pattern.rightSet t) (Pattern.slots_cover t) i j e α ν β w he hα hν hβ hw proj
    refine (tendsto_finsetSum Finset.univ (fun t _ => hh t)).congr' (Eventually.of_forall fun T => ?_)
    change _ = proj ((Real.log T:ℂ)*scaledMasked l r i j θ T e α ν β w)
    rw [scaledMasked_shapes l r hl hr,Finset.mul_sum,map_sum]
  have hh := actual_mask_error_tendsto rh l r i j hθ ht hρ hρl e α ν β w he hα hν hβ hw
  have hd := (proj.continuous.tendsto 0).comp hh
  simpa only [Function.comp_def,mul_sub,map_sub,map_zero,sub_add_cancel,zero_add,G] using hd.add hg

end FortyBoxGram.Physical
end
