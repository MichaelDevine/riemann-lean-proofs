/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPhysicalPolar
open MeasureTheory Filter Topology Complex BHB BHB.MTP Distinct67
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def polarLead (l r : Label) (i j : ℕ) (θ : ℝ) (wt : Weight) (a b c d : ℂ) :=
  jjLimit l r i j θ wt a b c d+jjLimit r l j i θ wt a b c d

theorem marked_mixed_cubic (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) (wt : Weight) {θ : ℝ} (hθ : 0<θ) (ht : θ<1/2) :
    Tendsto (fun T : ℝ => DDc radius (mixedMain l r i j wt θ T)) atTop (nhds (DDc radius (polarLead l r i j θ wt))) := by
  let g := FortyBoxMellin.marked l (i+1) θ
  let h := FortyBoxMellin.marked r (j+1) θ
  obtain ⟨E,hE,he⟩ := mixedMain_near rh l r i j wt hθ ht
  obtain ⟨A,hA⟩ := crossJJ_bounded rh i j wt hθ ht.le
  obtain ⟨B,hB⟩ := crossJJ_bounded rh j i wt hθ ht.le
  apply ddc_dominated (by norm_num [radius]) (K:=1+A+B)
  · filter_upwards [normMain_poly (midFamily g h) wt θ,normMain_poly g wt θ,normMain_poly h wt θ] with T hm hg hh
    exact ((hm.const_mul 4).sub hg).sub hh
  · filter_upwards [he,hA,hB,hE.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with T he ha hb h1
    intro a b c d hα hβ hγ hd
    let M := mixedMain l r i j wt θ T a b c d
    let X := scaledJJ l r i j wt θ T a b c d
    let Y := scaledJJ r l j i wt θ T a b c d
    have hh : ‖M-(X+Y)‖≤E T := he a b c d hα hβ hγ hd
    have hx : ‖X‖≤A := ha a b c d hα hβ hγ hd l r
    have hy : ‖Y‖≤B := hb a b c d hα hβ hγ hd r l
    have tr : ‖M‖≤‖M-(X+Y)‖+‖X+Y‖ := by simpa only [sub_add_cancel] using norm_add_le (M-(X+Y)) (X+Y)
    change ‖M‖≤1+A+B
    linarith [norm_add_le X Y]
  · intro a b c d ha hb hc hd
    have hx := marked_JJ_tendsto rh l r hl hr i j wt hθ ht.le a b c d ha hb hc hd
    have hy := marked_JJ_tendsto rh r l hr hl j i wt hθ ht.le a b c d ha hb hc hd
    have hh : Tendsto (fun T => mixedMain l r i j wt θ T a b c d-
        (scaledJJ l r i j wt θ T a b c d+scaledJJ r l j i wt θ T a b c d)) atTop (nhds 0) :=
      squeeze_zero_norm' (he.mono fun T h => h a b c d ha hb hc hd) hE
    have Hxy : Tendsto (fun T => scaledJJ l r i j wt θ T a b c d+scaledJJ r l j i wt θ T a b c d) atTop
        (nhds (polarLead l r i j θ wt a b c d)) := hx.add hy
    simpa only [sub_add_cancel,zero_add] using hh.add Hxy

def polarMainP (l r : Label) (i j : ℕ) (θ : ℝ) (wt : Weight) (T : ℝ) : ℂ :=
  let g := FortyBoxMellin.marked l (i+1) θ
  let h := FortyBoxMellin.marked r (j+1) θ
  4*FortyBoxMellin.BHB.MainP (midFamily g h) wt.h θ T-FortyBoxMellin.BHB.MainP g wt.h θ T-
    FortyBoxMellin.BHB.MainP h wt.h θ T

/-- The actual finite Ramanujan mean from the zero trace, including the
original exterior cubic derivative. The polarization is twice the real
cross pairing when the two ordered pairs are combined. -/
theorem marked_MainP_tendsto (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) (wt : Weight) {θ : ℝ} (hθ : 0<θ) (ht : θ<1/2) :
    Tendsto (fun T : ℝ => (-(π:ℂ)/(T:ℂ))*((Real.log T:ℂ)^3)⁻¹*polarMainP l r i j θ wt T) atTop
      (nhds (DDc radius (polarLead l r i j θ wt))) := by
  let g := FortyBoxMellin.marked l (i+1) θ
  let h := FortyBoxMellin.marked r (j+1) θ
  apply (marked_mixed_cubic rh l r hl hr i j wt hθ ht).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),normMain_poly (midFamily g h) wt θ,
      normMain_poly g wt θ,normMain_poly h wt θ] with T hT hm hg hh
  change DDc radius (fun a b c d => 4*normMain (midFamily g h) wt θ T a b c d-
    normMain g wt θ T a b c d-normMain h wt θ T a b c d) = _
  rw [DDc_sub (by norm_num [radius]) ((hm.const_mul 4).sub hg) hh,
    DDc_sub (by norm_num [radius]) (hm.const_mul 4) hg,DDc_const_mul,
    normMain_cubic _ _ hT,normMain_cubic _ _ hT,normMain_cubic _ _ hT]
  change _=(-(π:ℂ)/(T:ℂ))*((Real.log T:ℂ)^3)⁻¹*(4*FortyBoxMellin.BHB.MainP (midFamily g h) wt.h θ T-
    FortyBoxMellin.BHB.MainP g wt.h θ T-FortyBoxMellin.BHB.MainP h wt.h θ T)
  ring
end FortyBoxGram.Physical
end
