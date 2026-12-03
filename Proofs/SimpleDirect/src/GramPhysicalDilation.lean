/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import LocalisedPublic

open MeasureTheory Complex BHB.MTP
noncomputable section
namespace FortyBoxGram.Physical

theorem integral_dilate (L v : ℝ) (f : ℝ → ℂ) :
    (∫ t in (0:ℝ)..L*v, f t) = (L:ℂ)*(∫ u in (0:ℝ)..v, f (L*u)) := by
  simpa only [mul_zero,Complex.real_smul] using
    (intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=v) f L).symm

theorem cv_dilate {L : ℝ} (hL : L≠0) {f g F G : ℝ → ℂ}
    (hF : ∀ v, F (L*v)=f v/(L:ℂ)) (hG : ∀ v, G (L*v)=g v/(L:ℂ)) (v : ℝ) :
    cv F G (L*v) = cv f g v/(L:ℂ) := by
  have hc : (L:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hL
  unfold cv
  rw [integral_dilate]
  have he (u : ℝ) : F (L*u)*G (L*v-L*u) =
      ((L:ℂ)⁻¹)^2*(f u*g (v-u)) := by
    rw [←mul_sub,hF,hG]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  field_simp [hc]

theorem Dker_dilate {L : ℝ} (hL : L≠0) (e a n b w : ℂ) (v : ℝ) :
    Dker (e/L) (a/L) (n/L) (b/L) (w/L) (L*v) = Dker e a n b w v/L := by
  have hc : (L:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hL
  have h1 (v : ℝ) : x1 (e/L) (w/L) (L*v) = x1 e w v/L := by
    unfold x1
    rw [Complex.ofReal_mul,show (e/(L:ℂ)+w/L)*((L:ℂ)*v)=(e+w)*v by field_simp [hc]]
    ring
  have h2 (v : ℝ) : x2 (n/L) (b/L) (w/L) (L*v) = x2 n b w v/L := by
    unfold x2
    rw [Complex.ofReal_mul,show (w/(L:ℂ)-n/L)*((L:ℂ)*v)=(w-n)*v by field_simp [hc]]
    ring
  have h3 (v : ℝ) : x3 (a/L) (w/L) (L*v) = x3 a w v/L := by unfold x3; ring
  unfold Dker
  rw [h1,h2,h3,cv_dilate hL h1 h2,cv_dilate hL h1 h3,cv_dilate hL h2 h3,
    cv_dilate hL h1 (cv_dilate hL h2 h3)]
  ring

theorem AAm_dilate {L : ℝ} (hL : L≠0) (g : Distinct67.WPC.Tap) (θ v : ℝ) (s : ℂ) :
    Distinct67.WPC.BHB.MTP.AAm g (L*θ) (s/L) (L*v) =
    Distinct67.WPC.BHB.MTP.AAm g θ s v/L := by
  have he : (L*v)/(L*θ)=v/θ := by rw [mul_div_mul_left _ _ hL]
  unfold Distinct67.WPC.BHB.MTP.AAm
  rw [he]
  push_cast
  ring

theorem QQm_dilate {L : ℝ} (hL : L≠0) (g : Distinct67.WPC.Tap) (θ v : ℝ) (e a n b w : ℂ) :
    Distinct67.WPC.BHB.MTP.QQm g (L*θ) (e/L) (a/L) (n/L) (b/L) (w/L) (L*v) =
    Distinct67.WPC.BHB.MTP.QQm g θ e a n b w v/L := by
  let d := fun x : ℝ => ((g.P.derivative.eval x:ℝ):ℂ)
  change ((1/(L*θ):ℝ):ℂ) * (d ((L*v)/(L*θ)) +
    ∫ t in (0:ℝ)..L*v, d ((L*v-t)/(L*θ))*
      Dker (e/L) (a/L) (n/L) (b/L) (w/L) t) = _
  have hcancel (x : ℝ) : (L*x)/(L*θ)=x/θ := mul_div_mul_left x θ hL
  rw [hcancel,integral_dilate]
  have he (t : ℝ) :
      d ((L*v-L*t)/(L*θ))*Dker (e/L) (a/L) (n/L) (b/L) (w/L) (L*t) =
        (L:ℂ)⁻¹*(d ((v-t)/θ)*Dker e a n b w t) := by
    rw [←mul_sub,hcancel,Dker_dilate hL]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  have hc : (L:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hL
  rw [←mul_assoc (L:ℂ),mul_inv_cancel₀ hc,one_mul]
  change _ = (((1/θ:ℝ):ℂ)*(d (v/θ)+∫ t in (0:ℝ)..v, d ((v-t)/θ)*Dker e a n b w t))/L
  push_cast
  ring

end FortyBoxGram.Physical
end
