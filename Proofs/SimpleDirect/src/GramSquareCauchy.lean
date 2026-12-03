/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import MarkedBoundedPhysical
open Complex BHB.MTP
open scoped Real
noncomputable section
namespace FortyBoxGram.Native

private theorem sq_ne_center {r : ℝ} {c z : ℂ} (hc : ‖c‖ < r) (hz : z ∈ sqBdy r) : z ≠ c := by
  intro h
  have hb := norm_ge_of_mem_sqBdy hz
  rw [h] at hb
  exact (not_lt_of_ge hb) hc

private theorem cont_inv_shift {r : ℝ} {c : ℂ} (hc : ‖c‖<r) :
    ContinuousOn (fun z : ℂ => (z-c)⁻¹) (sqBdy r) :=
  (continuous_id.continuousOn.sub continuousOn_const).inv₀
    (fun _ hz => sub_ne_zero.mpr (sq_ne_center hc hz))

/-- The branch of log(1-c/z) is single-valued throughout the square
boundary, since |c/z|<1. Its derivative moves the pole from zero to c. -/
theorem sq_int_inv_shift {r : ℝ} {c : ℂ} (hc : ‖c‖<r) :
    sqInt r (fun z : ℂ => (z-c)⁻¹) = 2*π*I := by
  have hr : 0<r := (norm_nonneg c).trans_lt hc
  have hz0 (z : ℂ) (hz : z ∈ sqBdy r) := SQ.ne_zero_of_mem_sqBdy hr hz
  have cinv : ContinuousOn (fun z : ℂ => z⁻¹) (sqBdy r) :=
    continuous_id.continuousOn.inv₀ hz0
  have hd : sqInt r (fun z : ℂ => (z-c)⁻¹-z⁻¹) = 0 := by
    apply SQ.sqInt_eq_zero_of_hasDerivAt hr.le (F := fun z : ℂ => Complex.log (1-c/z))
    · intro z hz
      have hn := hz0 z hz
      have he := sub_ne_zero.mpr (sq_ne_center hc hz)
      have hnrm : ‖c/z‖<1 := by
        rw [norm_div,div_lt_one (norm_pos_iff.mpr hn)]
        exact hc.trans_le (norm_ge_of_mem_sqBdy hz)
      have hcut : (1-c/z) ∈ slitPlane := by
        left
        simp only [sub_re,one_re]
        linarith [Complex.re_le_norm (c/z)]
      have hp : 1-c/z ≠ 0 := by
        intro h
        have hd' : c/z=1 := by linear_combination -h
        rw [hd',norm_one] at hnrm
        linarith
      have h := (((hasDerivAt_const z c).div (hasDerivAt_id' z) hn).const_sub 1).clog hcut
      simp only [Pi.div_apply] at h
      apply h.congr_deriv
      field_simp [hn,he,hp]
      <;> ring
    · exact (cont_inv_shift hc).sub cinv
  rw [sqInt_sub hr.le (cont_inv_shift hc) cinv, sub_eq_zero] at hd
  have h0 := sqInt_inv_pow hr 0
  rw [hd]
  simpa only [Nat.zero_add,pow_one,if_true] using h0

theorem square_cauchy {r : ℝ} {c : ℂ} (hc : ‖c‖<r) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    sqInt r (fun z : ℂ => f z/(z-c)) = f c*(2*π*I) := by
  have hr : 0<r := (norm_nonneg c).trans_lt hc
  have hd : Differentiable ℂ (dslope f c) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (c := c)
      (s := Set.univ) Filter.univ_mem (f := f)).mpr hf.differentiableOn)
  have he : sqInt r (fun z : ℂ => f z/(z-c)) =
      sqInt r (fun z : ℂ => f c*(z-c)⁻¹ + dslope f c z) := by
    apply sqInt_congr hr.le
    intro z hz
    have hn := sq_ne_center hc hz
    rw [dslope_of_ne _ hn,slope_def_field]
    field_simp [sub_ne_zero.mpr hn]
    <;> ring
  have hg : ContinuousOn (fun z : ℂ => f c*(z-c)⁻¹) (sqBdy r) := continuousOn_const.mul (cont_inv_shift hc)
  rw [he,sqInt_add hr.le hg hd.continuous.continuousOn,
      sqInt_const_mul,sq_int_inv_shift hc,sqInt_eq_zero_of_differentiable hr.le hd,add_zero]

/-- The actual leading zeta quotient of the retained proof. Distinct
nodes suffice for the finite-difference extraction of each marked Gram. -/
theorem zeta_lead_three_poles {r : ℝ} (α ν β : ℂ) (hα : ‖α‖<r) (hνβ : ‖ν+β‖<r)
    (h1 : α ≠ 0) (h2 : ν+β ≠ 0) (h3 : α ≠ ν+β)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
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
    hf.continuous.continuousOn.div (continuous_id.continuousOn.sub continuousOn_const)
      (fun _ hz => sub_ne_zero.mpr (sq_ne_center hc hz))
  have hA : ContinuousOn (fun z => A*g 0 z) (sqBdy r) := continuousOn_const.mul (hg 0 h0)
  have hB : ContinuousOn (fun z => B*g (-α) z) (sqBdy r) := continuousOn_const.mul (hg (-α) h1')
  have hC : ContinuousOn (fun z => C*g (-(ν+β)) z) (sqBdy r) :=
    continuousOn_const.mul (hg (-(ν+β)) h2')
  have hd : sqInt r (fun z => f z*Zl z α ν β) =
      sqInt r (fun z => (A*g 0 z + B*g (-α) z) + C*g (-(ν+β)) z) := by
    apply sqInt_congr hr.le
    intro z hz
    have hz0 := SQ.ne_zero_of_mem_sqBdy hr hz
    have hza : z+α ≠ 0 := by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr (sq_ne_center h1' hz)
    have hzb : z+(ν+β) ≠ 0 := by simpa only [sub_neg_eq_add] using sub_ne_zero.mpr (sq_ne_center h2' hz)
    simp only [g,A,B,C,Zl,sub_zero,sub_neg_eq_add,add_assoc z ν β]
    field_simp [hz0,hza,hzb,h1,h2,sub_ne_zero.mpr h3,sub_ne_zero.mpr h3.symm]
    <;> ring
  have hAB : ContinuousOn (fun z => A*g 0 z + B*g (-α) z) (sqBdy r) := hA.add hB
  rw [hd,sqInt_add hr.le hAB hC,sqInt_add hr.le hA hB]
  simp only [sqInt_const_mul,g,square_cauchy h0 hf,square_cauchy h1' hf,square_cauchy h2' hf,A,B,C]
  ring

end FortyBoxGram.Native
end
