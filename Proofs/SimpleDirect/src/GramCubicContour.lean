/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramCircleDominated
open Filter Topology Complex BHB.MTP
open scoped Real
noncomputable section
namespace FortyBoxGram.Native

private theorem circle2 {r : ℝ} (hr : 0<r) (m n : ℕ) {F : ℝ → ℂ → ℂ → ℂ} {G : ℂ → ℂ → ℂ} {K : ℝ}
    (hc : ∀ᶠ T in atTop, ContinuousOn (fun z : ℂ × ℂ => F T z.1 z.2) (Metric.sphere 0 r ×ˢ Metric.sphere 0 r))
    (hk : ∀ᶠ T in atTop, ∀ a b : ℂ, ‖a‖=r → ‖b‖=r → ‖F T a b‖ ≤ K)
    (hp : ∀ a b : ℂ, ‖a‖=r → ‖b‖=r → Tendsto (fun T => F T a b) atTop (nhds (G a b))) :
    Tendsto (fun T => cc r m (fun a => cc r n (F T a))) atTop (nhds (cc r m (fun a => cc r n (G a)))) := by
  apply circle_dominated hr m (K:=K/r^n)
  · filter_upwards [hc] with T h; exact continuousOn_cc hr n h
  · filter_upwards [hk] with T h a ha; exact norm_cc_le hr n fun b hb => h a b ha hb
  · intro a ha
    apply circle_dominated hr n (K:=K)
    · filter_upwards [hc] with T h; exact CA.continuousOn_slice h ha
    · filter_upwards [hk] with T h b hb; exact h a b ha hb
    · exact fun b hb => hp a b ha hb

private theorem circle3 {r : ℝ} (hr : 0<r) (m n k : ℕ) {F : ℝ → ℂ → ℂ → ℂ → ℂ} {G : ℂ → ℂ → ℂ → ℂ} {K : ℝ}
    (hc : ∀ᶠ T in atTop, ContinuousOn (fun z : ℂ × ℂ × ℂ => F T z.1 z.2.1 z.2.2)
      (Metric.sphere 0 r ×ˢ Metric.sphere 0 r ×ˢ Metric.sphere 0 r))
    (hk : ∀ᶠ T in atTop, ∀ a b c : ℂ, ‖a‖=r → ‖b‖=r → ‖c‖=r → ‖F T a b c‖ ≤ K)
    (hp : ∀ a b c : ℂ, ‖a‖=r → ‖b‖=r → ‖c‖=r → Tendsto (fun T => F T a b c) atTop (nhds (G a b c))) :
    Tendsto (fun T => cc r m (fun a => cc r n (fun b => cc r k (F T a b)))) atTop
      (nhds (cc r m (fun a => cc r n (fun b => cc r k (G a b))))) := by
  apply circle2 hr m n (K:=K/r^k)
  · filter_upwards [hc] with T h; exact CA.continuousOn_cc2 hr k h
  · filter_upwards [hk] with T h a b ha hb; exact norm_cc_le hr k fun c hc => h a b c ha hb hc
  · intro a b ha hb
    apply circle_dominated hr k (K:=K)
    · filter_upwards [hc] with T h
      exact h.comp (by fun_prop : Continuous fun c : ℂ => (a,b,c)).continuousOn
        (fun c hc => ⟨by simpa using ha,by simpa using hb,hc⟩)
    · filter_upwards [hk] with T h c hc; exact h a b c ha hb hc
    · exact fun c hc => hp a b c ha hb hc

theorem ddc_dominated {r : ℝ} (hr : 0<r) {F : ℝ → ℂ → ℂ → ℂ → ℂ → ℂ} {G : ℂ → ℂ → ℂ → ℂ → ℂ} {K : ℝ}
    (hc : ∀ᶠ T in atTop, PolyCont r (F T))
    (hk : ∀ᶠ T in atTop, ∀ a b c d : ℂ, ‖a‖≤r → ‖b‖≤r → ‖c‖≤r → ‖d‖≤r → ‖F T a b c d‖ ≤ K)
    (hp : ∀ a b c d : ℂ, ‖a‖≤r → ‖b‖≤r → ‖c‖≤r → ‖d‖≤r → Tendsto (fun T => F T a b c d) atTop (nhds (G a b c d))) :
    Tendsto (fun T => DDc r (F T)) atTop (nhds (DDc r G)) := by
  have h0 : ‖(0:ℂ)‖ ≤ r := by simpa using hr.le
  have H1 := circle2 hr 2 1 (F:=fun T a c => F T a 0 c 0) (G:=fun a c => G a 0 c 0)
    (hc.mono fun T h => CA.polyCont_slice₁₃ hr.le h)
    (hk.mono fun T h a c ha hc => h a 0 c 0 ha.le h0 hc.le h0)
    (fun a c ha hc => hp a 0 c 0 ha.le h0 hc.le h0)
  have H2 := circle3 hr 1 1 1 (F:=fun T a b c => F T a b c 0) (G:=fun a b c => G a b c 0)
    (hc.mono fun T h => CA.polyCont_slice₁₂₃ hr.le h)
    (hk.mono fun T h a b c ha hb hc => h a b c 0 ha.le hb.le hc.le h0)
    (fun a b c ha hb hc => hp a b c 0 ha.le hb.le hc.le h0)
  have H3 := circle3 hr 1 1 1 (F:=fun T a d c => F T a 0 c d) (G:=fun a d c => G a 0 c d)
    (hc.mono fun T h => CA.polyCont_slice₁₄₃ hr.le h)
    (hk.mono fun T h a d c ha hd hc => h a 0 c d ha.le h0 hc.le hd.le)
    (fun a d c ha hd hc => hp a 0 c d ha.le h0 hc.le hd.le)
  exact (((H1.const_mul 2).add H2).add H3).neg

theorem ddc_scaled (r L : ℝ) (hL : L ≠ 0) (f : ℂ → ℂ → ℂ → ℂ → ℂ) :
    DDc (r/L) f = (L:ℂ)^3 * DDc r (fun a b c d => f (a/L) (b/L) (c/L) (d/L)) := by
  simp only [DDc,cc_scaled _ _ _ _ hL,cc_const_mul,zero_div]
  ring
end FortyBoxGram.Native
end
