/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPhysicalSquare

open MeasureTheory Filter Topology Complex BHB BHB.MTP Distinct67
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def normMain (g : FortyBoxMellin.Family) (wt : Weight) (θ T : ℝ) (a b c d : ℂ) : ℂ :=
  let L := (Real.log T:ℂ)
  (-(π:ℂ)/(T:ℂ)) * FortyBoxMellin.BHB.MTP.MainPsh g wt.h θ T (a/L) (b/L) (c/L) (d/L)

def ownJJ (g : FortyBoxMellin.Family) (wt : Weight) (θ T : ℝ) (a b c d : ℂ) : ℂ :=
  let L := (Real.log T:ℂ)
  FortyBoxMellin.BHB.MTP.JJ g wt.h θ T (a/L) (b/L) (c/L) (d/L)

theorem main_JJ_scaled (g : FortyBoxMellin.Family) (rh : RiemannHypothesis) (wt : Weight)
    {θ : ℝ} (hθ : 0<θ) (ht : θ<1/2) :
    ∃ E : ℝ → ℝ, Tendsto E atTop (nhds 0) ∧ ∀ᶠ T : ℝ in atTop, ∀ a b c d : ℂ,
      ‖a‖≤radius → ‖b‖≤radius → ‖c‖≤radius → ‖d‖≤radius →
      ‖normMain g wt θ T a b c d-ownJJ g wt θ T a b c d‖ ≤ E T := by
  obtain ⟨C,η,T₀,hη,h⟩ := FortyBoxMellin.BHB.MTP.MainPsh_approx g rh wt hθ ht
  refine ⟨fun T => π*C*T^(-η),?_,?_⟩
  · simpa only [mul_zero] using (tendsto_rpow_neg_atTop hη).const_mul (π*C)
  filter_upwards [eventually_ge_atTop T₀,eventually_gt_atTop (1:ℝ)] with T hT0 ht
  intro a b c d ha hb hc hd
  have hT : 0 < T := zero_lt_one.trans ht
  let L := Real.log T
  have hL : 0 < L := Real.log_pos ht
  have hn (z : ℂ) (hp : ‖z‖≤radius) : ‖z/(L:ℂ)‖≤rhoT T := by
    rw [norm_scaled _ hL,←radius_at]; exact div_le_div_of_nonneg_right hp hL.le
  have H := h T hT0 (a/L) (b/L) (c/L) (d/L) (hn a ha) (hn b hb) (hn c hc) (hn d hd)
  let S := FortyBoxMellin.BHB.MTP.MainPsh g wt.h θ T (a/L) (b/L) (c/L) (d/L)
  let J := ownJJ g wt θ T a b c d
  have hπ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hTc : (T:ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
  have eq : normMain g wt θ T a b c d-J =
      (-(π:ℂ)/(T:ℂ))*(S-(-2)*(((T/(2*π):ℝ):ℂ)*J)) := by
    change (-(π:ℂ)/(T:ℂ))*S-J=_
    push_cast; field_simp [hπ,hTc] <;> ring
  rw [eq,norm_mul,norm_div,norm_neg,Complex.norm_of_nonneg Real.pi_pos.le,Complex.norm_of_nonneg hT.le]
  refine (mul_le_mul_of_nonneg_left H (div_nonneg Real.pi_pos.le hT.le)).trans_eq ?_
  rw [show (1:ℝ)-η=1+(-η) by ring,Real.rpow_add hT,Real.rpow_one]
  field_simp [hT.ne']

theorem mid_JJ {wt : Weight} {g h : FortyBoxMellin.Family} {θ T : ℝ} {a b c d : ℂ}
    (hT : 1<T)
    (hc : ∀ u, u=g ∨ u=h → ∀ v, v=g ∨ v=h →
      ContinuousOn (fun e => Ht wt.h (1+e)*(((T/(2*π):ℝ):ℂ)^e)*Zsh a b c (1+e)*
        crossSS u v (ymol θ T) e a b c d) (sqBdy (4*rhoT T))) :
    let f := fun (u v : FortyBoxMellin.Family) => (2*π*I)⁻¹*sqInt (4*rhoT T) (fun e =>
      Ht wt.h (1+e)*(((T/(2*π):ℝ):ℂ)^e)*Zsh a b c (1+e)*crossSS u v (ymol θ T) e a b c d)
    4*FortyBoxMellin.BHB.MTP.JJ (midFamily g h) wt.h θ T a b c d =
      f g g+f g h+f h g+f h h := by
  classical
  let v := fun e : ℂ => Ht wt.h (1+e)*(((T/(2*π):ℝ):ℂ)^e)*Zsh a b c (1+e)
  let s := fun (u k : FortyBoxMellin.Family) (e:ℂ) => v e*crossSS u k (ymol θ T) e a b c d
  have h₁ := hc g (by simp) g (by simp)
  have h₂ := hc g (by simp) h (by simp)
  have h₃ := hc h (by simp) g (by simp)
  have h₄ := hc h (by simp) h (by simp)
  let r := 4*rhoT T
  have hr : 0≤r := mul_nonneg (by norm_num) (rhoT_pos hT).le
  have ha : sqInt r (fun e => 4*(v e*FortyBoxMellin.BHB.MTP.SS (midFamily g h) (ymol θ T) e a b c d)) =
    sqInt r (fun e => s g g e+s g h e+s h g e+s h h e) := by
    apply sqInt_congr hr
    intro e _
    dsimp only [s]; rw [mul_left_comm,mid_four]; ring
  change ContinuousOn (s g g) (sqBdy r) at h₁
  change ContinuousOn (s g h) (sqBdy r) at h₂
  change ContinuousOn (s h g) (sqBdy r) at h₃
  change ContinuousOn (s h h) (sqBdy r) at h₄
  have c12 : ContinuousOn (fun e => s g g e+s g h e) (sqBdy r) := h₁.add h₂
  have c123 : ContinuousOn (fun e => s g g e+s g h e+s h g e) (sqBdy r) := c12.add h₃
  rw [sqInt_const_mul,sqInt_add hr c123 h₄,sqInt_add hr c12 h₃,sqInt_add hr h₁ h₂] at ha
  dsimp only [FortyBoxMellin.BHB.MTP.JJ]
  change 4*((2*π*I)⁻¹*sqInt r _)=_
  linear_combination (2*π*I)⁻¹*ha
end FortyBoxGram.Physical
end
