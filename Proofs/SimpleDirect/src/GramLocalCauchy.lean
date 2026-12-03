/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramSquareCauchy
open Complex BHB.MTP
open scoped Real
noncomputable section
namespace FortyBoxGram.Native

def rightHalf : Set ℂ := {z | -(1:ℝ)<z.re}

theorem square_in_half {r : ℝ} (hr : r<1) : sqBdy r ⊆ rightHalf := by
  intro z hz
  have hx : |z.re|≤r := (le_max_left _ _).trans_eq (show max |z.re| |z.im|=r from hz)
  exact (show -1 < -r by linarith).trans_le (abs_le.mp hx).1

theorem rectangle_in_half {r : ℝ} (hr : 0≤r) (hu : r<1) :
    Complex.Rectangle (-(r:ℂ)-r*I) (r+r*I) ⊆ rightHalf := by
  intro z hz
  have hx := hz.1
  change z.re ∈ Set.uIcc (-(r:ℂ)-r*I).re ((r:ℂ)+r*I).re at hx
  simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,Complex.add_re,add_zero,
    Set.uIcc_of_le (show -r≤r by linarith)] at hx
  exact (show -1 < -r by linarith).trans_le hx.1

theorem node_in_half {r : ℝ} (hu : r<1) {c : ℂ} (hc : ‖c‖<r) : c ∈ rightHalf := by
  have := (neg_le_abs c.re).trans (Complex.abs_re_le_norm c)
  change -1<c.re; linarith

private theorem local_ne_center {r : ℝ} {c z : ℂ} (hc : ‖c‖ < r) (hz : z ∈ sqBdy r) : z ≠ c := by
  intro h
  have hb := norm_ge_of_mem_sqBdy hz
  rw [h] at hb
  exact (not_lt_of_ge hb) hc

private theorem local_cont_inv {r : ℝ} {c : ℂ} (hc : ‖c‖<r) :
    ContinuousOn (fun z : ℂ => (z-c)⁻¹) (sqBdy r) :=
  (continuous_id.continuousOn.sub continuousOn_const).inv₀
    (fun _ hz => sub_ne_zero.mpr (local_ne_center hc hz))

theorem local_square_cauchy {r : ℝ} (hu : r<1) {c : ℂ} (hc : ‖c‖<r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f rightHalf) :
    sqInt r (fun z : ℂ => f z/(z-c)) = f c*(2*π*I) := by
  have hr : 0<r := (norm_nonneg c).trans_lt hc
  have hU : IsOpen rightHalf := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (dslope f c) rightHalf :=
    Complex.differentiableOn_dslope (hU.mem_nhds (node_in_half hu hc)) |>.mpr hf
  have hb := square_in_half hu
  have hz : sqInt r (dslope f c) = 0 := by
    rw [sqInt_eq_rectangleIntegral]
    exact HolomorphicOn.vanishesOnRectangle hd (rectangle_in_half hr.le hu)
  have he : sqInt r (fun z : ℂ => f z/(z-c)) =
      sqInt r (fun z : ℂ => f c*(z-c)⁻¹ + dslope f c z) := by
    apply sqInt_congr hr.le
    intro z hz
    have hn := local_ne_center hc hz
    rw [dslope_of_ne _ hn,slope_def_field]
    field_simp [sub_ne_zero.mpr hn]
    <;> ring
  have hg : ContinuousOn (fun z : ℂ => f c*(z-c)⁻¹) (sqBdy r) := continuousOn_const.mul (local_cont_inv hc)
  rw [he,sqInt_add hr.le hg (hd.continuousOn.mono hb),
      sqInt_const_mul,sq_int_inv_shift hc,hz,add_zero]

/-- The actual leading zeta quotient of the retained proof. Distinct
nodes suffice for the finite-difference extraction of each marked Gram. -/
theorem local_zeta_poles {r : ℝ} (hu : r<1) (α ν β : ℂ) (hα : ‖α‖<r) (hνβ : ‖ν+β‖<r)
    (h1 : α ≠ 0) (h2 : ν+β ≠ 0) (h3 : α ≠ ν+β)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f rightHalf) :
    sqInt r (fun z => f z * Zl z α ν β) =
      (ν/(α*(ν+β))*f 0 + (ν-α)/((-α)*(ν+β-α))*f (-α)
        + (-β)/((-(ν+β))*(α-(ν+β)))*f (-(ν+β))) * (2*π*I) := by
  have hr : 0<r := (norm_nonneg _).trans_lt hα
  let A := ν/(α*(ν+β))
  let B := (ν-α)/((-α)*(ν+β-α))
  let C := (-β)/((-(ν+β))*(α-(ν+β)))
  let g := fun (c z : ℂ) => f z/(z-c)
  have h0 : ‖(0:ℂ)‖<r := by simpa
  have h1' : ‖-α‖<r := by simpa only [norm_neg] using hα
  have h2' : ‖-(ν+β)‖<r := by simpa only [norm_neg] using hνβ
  have hg (c : ℂ) (hc : ‖c‖<r) : ContinuousOn (g c) (sqBdy r) :=
    (hf.continuousOn.mono (square_in_half hu)).div (continuous_id.continuousOn.sub continuousOn_const)
      (fun _ hz => sub_ne_zero.mpr (local_ne_center hc hz))
  have hA : ContinuousOn (fun z => A*g 0 z) (sqBdy r) := continuousOn_const.mul (hg 0 h0)
  have hB : ContinuousOn (fun z => B*g (-α) z) (sqBdy r) := continuousOn_const.mul (hg (-α) h1')
  have hC : ContinuousOn (fun z => C*g (-(ν+β)) z) (sqBdy r) :=
    continuousOn_const.mul (hg (-(ν+β)) h2')
  have hd : sqInt r (fun z => f z*Zl z α ν β) =
      sqInt r (fun z => (A*g 0 z + B*g (-α) z) + C*g (-(ν+β)) z) := by
    apply sqInt_congr hr.le
    intro z hz
    have hz0 := SQ.ne_zero_of_mem_sqBdy hr hz
    have hza : z+α ≠ 0 := by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr (local_ne_center h1' hz)
    have hzb : z+(ν+β) ≠ 0 := by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr (local_ne_center h2' hz)
    simp only [g,A,B,C,Zl,sub_zero,sub_neg_eq_add,add_assoc z ν β]
    field_simp [hz0,hza,hzb,h1,h2,sub_ne_zero.mpr h3,sub_ne_zero.mpr h3.symm]
    <;> ring
  have hAB : ContinuousOn (fun z => A*g 0 z + B*g (-α) z) (sqBdy r) := hA.add hB
  rw [hd,sqInt_add hr.le hAB hC,sqInt_add hr.le hA hB]
  simp only [sqInt_const_mul,g,local_square_cauchy hu h0 hf,local_square_cauchy hu h1' hf,local_square_cauchy hu h2' hf,A,B,C]
  ring

end FortyBoxGram.Native
end
