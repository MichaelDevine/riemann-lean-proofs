/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPrimeNormalization

open MeasureTheory Filter Topology Complex BHB BHB.MTP Distinct67
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def scaledJJ (l r : Label) (i j : ℕ) (wt : Weight) (θ T : ℝ) (a b c d : ℂ) :=
  let L := (Real.log T : ℂ)
  crossJJ l r i j wt θ T (a/L) (b/L) (c/L) (d/L)

def mixedMain (l r : Label) (i j : ℕ) (wt : Weight) (θ T : ℝ) (a b c d : ℂ) :=
  let g := FortyBoxMellin.marked l (i+1) θ
  let h := FortyBoxMellin.marked r (j+1) θ
  4*normMain (midFamily g h) wt θ T a b c d-normMain g wt θ T a b c d-normMain h wt θ T a b c d

theorem physical_mid_JJ (rh : RiemannHypothesis) (l r : Label) (i j : ℕ) (wt : Weight) (θ : ℝ) :
    let g := FortyBoxMellin.marked l (i+1) θ
    let h := FortyBoxMellin.marked r (j+1) θ
    ∀ᶠ T : ℝ in atTop, ∀ a b c d : ℂ, ‖a‖≤radius → ‖b‖≤radius → ‖c‖≤radius → ‖d‖≤radius →
      4*ownJJ (midFamily g h) wt θ T a b c d-ownJJ g wt θ T a b c d-ownJJ h wt θ T a b c d =
      scaledJJ l r i j wt θ T a b c d+scaledJJ r l j i wt θ T a b c d := by
  let g := FortyBoxMellin.marked l (i+1) θ
  let h := FortyBoxMellin.marked r (j+1) θ
  obtain ⟨N₁,h1⟩ := continuousOn_cross_integrand g g rh wt θ
  obtain ⟨N₂,h2⟩ := continuousOn_cross_integrand g h rh wt θ
  obtain ⟨N₃,h3⟩ := continuousOn_cross_integrand h g rh wt θ
  obtain ⟨N₄,h4⟩ := continuousOn_cross_integrand h h rh wt θ
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop N₁,eventually_ge_atTop N₂,
    eventually_ge_atTop N₃,eventually_ge_atTop N₄] with T ht hN1 hN2 hN3 hN4
  intro a b c d ha hb hc hd
  let L := Real.log T
  have hL := Real.log_pos ht
  have hn (z : ℂ) (hz : ‖z‖≤radius) : ‖z/(L:ℂ)‖ ≤ rhoT T := by
    rw [norm_scaled _ hL,←radius_at]; exact div_le_div_of_nonneg_right hz hL.le
  have HH := mid_JJ (g:=g) (h:=h) (wt:=wt) (θ:=θ) (a:=a/L) (b:=b/L) (c:=c/L) (d:=d/L) ht
    (fun u hu v hv => by
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · exact h1 T hN1 _ _ _ _ (hn a ha) (hn b hb) (hn c hc) (hn d hd)
      · exact h2 T hN2 _ _ _ _ (hn a ha) (hn b hb) (hn c hc) (hn d hd)
      · exact h3 T hN3 _ _ _ _ (hn a ha) (hn b hb) (hn c hc) (hn d hd)
      · exact h4 T hN4 _ _ _ _ (hn a ha) (hn b hb) (hn c hc) (hn d hd))
  change 4*ownJJ (midFamily g h) wt θ T a b c d = ownJJ g wt θ T a b c d+
    scaledJJ l r i j wt θ T a b c d+scaledJJ r l j i wt θ T a b c d+ownJJ h wt θ T a b c d at HH
  linear_combination HH

theorem mixedMain_near (rh : RiemannHypothesis) (l r : Label) (i j : ℕ) (wt : Weight)
    {θ : ℝ} (hθ : 0<θ) (ht : θ<1/2) :
    ∃ E : ℝ → ℝ, Tendsto E atTop (nhds 0) ∧ ∀ᶠ T : ℝ in atTop, ∀ a b c d : ℂ,
    ‖a‖≤radius → ‖b‖≤radius → ‖c‖≤radius → ‖d‖≤radius →
    ‖mixedMain l r i j wt θ T a b c d-(scaledJJ l r i j wt θ T a b c d+scaledJJ r l j i wt θ T a b c d)‖ ≤ E T := by
  let g := FortyBoxMellin.marked l (i+1) θ
  let h := FortyBoxMellin.marked r (j+1) θ
  obtain ⟨E,hE,h1⟩ := main_JJ_scaled (midFamily g h) rh wt hθ ht
  obtain ⟨D,hD,h2⟩ := main_JJ_scaled g rh wt hθ ht
  obtain ⟨K,hK,h3⟩ := main_JJ_scaled h rh wt hθ ht
  refine ⟨fun T => 4*E T+D T+K T,by simpa using (((hE.const_mul 4).add hD).add hK),?_⟩
  filter_upwards [h1,h2,h3,physical_mid_JJ rh l r i j wt θ] with T h1 h2 h3 h4
  intro a b c d ha hb hc hd
  let X := fun u => normMain u wt θ T a b c d-ownJJ u wt θ T a b c d
  rw [←h4 a b c d ha hb hc hd]
  change ‖(4*normMain (midFamily g h) wt θ T a b c d-_-_)-(4*ownJJ (midFamily g h) wt θ T a b c d-_-_)‖ ≤ _
  have eq : (4*normMain (midFamily g h) wt θ T a b c d-normMain g wt θ T a b c d-normMain h wt θ T a b c d)-
      (4*ownJJ (midFamily g h) wt θ T a b c d-ownJJ g wt θ T a b c d-ownJJ h wt θ T a b c d) =
      (4*X (midFamily g h)-X g)-X h := by dsimp only [X]; ring
  rw [eq]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ (h2 a b c d ha hb hc hd))) (h3 a b c d ha hb hc hd))
  rw [norm_mul,show ‖(4:ℂ)‖ = (4:ℝ) by norm_num]
  exact mul_le_mul_of_nonneg_left (h1 a b c d ha hb hc hd) (by norm_num)

end FortyBoxGram.Physical
end
