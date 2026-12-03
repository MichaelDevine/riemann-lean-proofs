/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramUniversalValue
import GramLocalCauchy
open MeasureTheory Filter Topology Complex BHB BHB.M2 BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def poleFamily (l r : Label) (i j : ℕ) (θ T : ℝ) (a b c d z : ℂ) : ℂ :=
  exp z*((Real.log T:ℂ)*scaledCross l r i j θ T z a b c d)

theorem analytic_poleFamily (l r : Label) (i j : ℕ) (θ : ℝ) (a b c d : ℂ) (hb : ‖b‖≤radius) :
    ∀ᶠ T : ℝ in atTop, DifferentiableOn ℂ (poleFamily l r i j θ T a b c d) rightHalf := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 3] with T hL
  let L := Real.log T
  have hp : 0<L := by change 0<Real.log T; linarith
  intro z hz
  have hz1 : -1<z.re := hz
  have hbr := (neg_le_abs b.re).trans ((Complex.abs_re_le_norm b).trans hb)
  have hpos : 0<(1+z/(L:ℂ)+b/(L:ℂ)).re := by
    simp only [Complex.add_re,Complex.one_re,Complex.div_ofReal_re]
    have hN : -L < z.re + b.re := by dsimp only [L]; dsimp [radius] at hbr; linarith
    have hd0 : -1 < (z.re+b.re)/L := by apply (lt_div_iff₀ hp).mpr; linarith
    rw [add_div] at hd0; linarith
  have h1 := differentiableAt_crossSS (FortyBoxMellin.marked l (i+1) θ) (FortyBoxMellin.marked r (j+1) θ)
    (ymol θ T) (α:=a/L) (ν:=b/L) (β:=c/L) (w:=d/L) hpos
  have h2 := DifferentiableAt.comp (f:=fun z : ℂ => z/(L:ℂ)) z h1 (by fun_prop)
  exact (Complex.differentiable_exp.differentiableAt.mul (differentiableAt_const _ |>.mul h2)).differentiableWithinAt

def poleSum (a b c : ℂ) (f : ℂ → ℂ) :=
  b/(a*(b+c))*f 0+(b-a)/((-a)*(b+c-a))*f (-a)+(-c)/((-(b+c))*(a-(b+c)))*f (-(b+c))

theorem zl_on_square (a b c : ℂ) (ha : ‖a‖≤radius) (hb : ‖b‖≤radius) (hc : ‖c‖≤radius) :
    ContinuousOn (fun z => Zl z a b c) (sqBdy (4*radius)) := by
  unfold Zl
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro z hz
  have h4 := norm_ge_of_mem_sqBdy hz
  have h6 : ‖z‖≤6*radius := (norm_le_of_mem_sqBdy hz).trans_eq (by ring)
  obtain ⟨h2a,_,h3a,_,_,_⟩ := ZN.shift_bounds h4 h6 ha hb hc
  have hpos : 0<radius := by norm_num [radius]
  exact mul_ne_zero (mul_ne_zero (ZN.ne_zero_of_le_norm hpos (by norm_num : (0:ℝ)<4) h4)
    (ZN.ne_zero_of_le_norm hpos (by norm_num : (0:ℝ)<3) h2a))
    (ZN.ne_zero_of_le_norm hpos (by norm_num : (0:ℝ)<2) h3a)

/-- Take the residues before the height limit. This avoids any assumption
of entire continuation for the explicit physical continuum integrals. -/
theorem jjUnit_poles (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) {θ : ℝ} (hθ : 0<θ) (ht : θ<1/2) (a b c d : ℂ) (ha : ‖a‖≤radius)
    (hb : ‖b‖≤radius) (hc : ‖c‖≤radius) (hd : ‖d‖≤radius) (hnA : a≠0) (hnBC : b+c≠0) (hne : a≠b+c) :
    jjUnit l r i j θ a b c d=poleSum a b c (fun z => exp z*crossLimitC l r i j θ z a b c d) := by
  let F := fun T => poleFamily l r i j θ T a b c d
  let G := fun z => exp z*crossLimitC l r i j θ z a b c d
  have hrad : 0<radius := by norm_num [radius]
  have hθr : radius*θ≤1/100 := by dsimp [radius]; linarith
  have hθ' : θ≤1 := by linarith
  have Hpoint (z : ℂ) (hz : ‖z‖≤6*radius) : Tendsto (fun T => F T z) atTop (nhds (G z)) :=
    (marked_crossSS_complex rh l r hl hr i j hθ hθ' hrad hθr z a b c d hz ha hb hc hd).const_mul (exp z)
  obtain ⟨K,hK,HK⟩ := scaled_cross_bounded rh i j hθ hθ' hrad hθr
  have hhol := analytic_poleFamily l r i j θ a b c d hb
  have hz (z : ℂ) (h : z ∈ sqBdy (4*radius)) : ‖z‖ ≤ 6*radius := (norm_le_of_mem_sqBdy h).trans_eq (by ring)
  have Hu := square_in_half (by norm_num [radius] : 4*radius<1)
  have Hlim := square_dominated (r:=4*radius) (by norm_num [radius]) (F:=fun T z => F T z*Zl z a b c)
    (G:=fun z => G z*Zl z a b c) (K:=Real.exp (6*radius)*K*(1/radius^2))
    (hhol.mono fun T h => (h.continuousOn.mono Hu).mul (zl_on_square a b c ha hb hc))
    (HK.mono fun T h z he => by
       have hz' := hz z he
       have hE : ‖exp z‖≤Real.exp (6*radius) := by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz')
       change ‖(exp z*((Real.log T:ℂ)*scaledCross l r i j θ T z a b c d))*Zl z a b c‖ ≤ _
       rw [norm_mul (_*_) _,norm_mul (exp z)]
       exact mul_le_mul (mul_le_mul hE (h z a b c d hz' ha hb hc hd l r) (norm_nonneg _) (Real.exp_pos _).le)
         (norm_Zl_le hrad (norm_ge_of_mem_sqBdy he) hz' ha hb hc) (norm_nonneg _) (by positivity))
    (fun z he => (Hpoint z (hz z he)).mul_const (Zl z a b c))
  have hn0 : ‖(0:ℂ)‖≤6*radius := by norm_num [radius]
  have hbc : ‖b+c‖ ≤ 2*radius := (norm_add_le b c).trans (by linarith)
  have H0 := Hpoint 0 hn0
  have HA := Hpoint (-a) (by rw [norm_neg]; linarith)
  have HB := Hpoint (-(b+c)) (by rw [norm_neg]; linarith)
  have Hres : Tendsto (fun T => poleSum a b c (F T)) atTop (nhds (poleSum a b c G)) :=
    ((H0.const_mul _).add (HA.const_mul _)).add (HB.const_mul _)
  have heq : ∀ᶠ T : ℝ in atTop, (fun T => (2*π*I)⁻¹*sqInt (4*radius) (fun z => F T z*Zl z a b c)) T = poleSum a b c (F T) := by
    filter_upwards [hhol] with T h
    rw [local_zeta_poles (by norm_num [radius]) a b c (by linarith : ‖a‖<4*radius)
      (by linarith : ‖b+c‖<4*radius) hnA hnBC hne _ h]
    unfold poleSum
    rw [mul_left_comm,inv_mul_cancel₀ Complex.two_pi_I_ne_zero,mul_one]
  have HH := tendsto_nhds_unique ((Hlim.const_mul ((2*π*I)⁻¹)).congr' heq) Hres
  rw [←HH]; unfold jjUnit
  apply congrArg (fun p : ℂ => (2*π*I:ℂ)⁻¹*p)
  apply sqInt_congr (by norm_num [radius])
  intro z _; dsimp only [G]; ring
end FortyBoxGram.Physical
end
