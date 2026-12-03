/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Lower and upper quadratic bounds on all smooth simple-stratum limits. -/
import JointStratumForms
noncomputable section
open Distinct67 Filter Topology FortyBoxProjection
open scoped BigOperators
namespace JointSmoothStrata
open M40FullTable

theorem avg_mono (w : TMA.HeightWeight) {T : ℝ} (ht : 1<T) {f g : Obs}
    (hf : Summable (term w f T)) (hg : Summable (term w g T))
    (h : ∀ z : Zero, f T z ≤ g T z) : avg w f T ≤ avg w g T :=
  div_le_div_of_nonneg_right (hf.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_left (h z) (TMA.cw_nonneg w T z)) hg)
    (mass_pos w ht).le

theorem energy_full (rh : RiemannHypothesis) (w : TMA.HeightWeight) (x : N→ℝ) :
    MomentLimit w (energy (lin x W)) (form x Otab x) := by
  rw [energy_eq]
  exact word_word rh w x x

theorem upper {t : ℕ→ℝ} {s : NN} (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (ht : Tendsto t atTop atTop) (hs : ∀ i j, Tendsto (fun n => S w (t n) i j) atTop (𝓝 (s i j)))
    (x : N→ℝ) : form x s x ≤ form x Otab x := by
  have H := energy_full rh w x
  apply le_of_tendsto_of_tendsto (form_converges rh w ht hs x) ((ordinary_limit H).comp ht)
  filter_upwards [ht.eventually (summable_eventually H),ht.eventually_gt_atTop 1] with n hn h1
  apply avg_mono w h1 (simple_summable hn) hn
  intro z
  by_cases e : Zeta23.zeroMult z=1 <;> simp [simplePart,gate,e,energy]

theorem reward_le (Q A : Field) (T : ℝ) (z : Zero)
    (hz : Zeta23.zeroMult z ≠ 1 → A T z=0) :
    reward Q A T z ≤ simplePart (energy Q) T z := by
  by_cases e : Zeta23.zeroMult z=1
  · simp [simplePart,gate,e,energy,reward,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
    nlinarith only [sq_nonneg ((Q T z).re-(A T z).re),sq_nonneg ((Q T z).im-(A T z).im)]
  · simp [simplePart,gate,e,reward,hz e]

theorem lower_rat {t : ℕ→ℝ} {s : NN} (rh : RiemannHypothesis) (w : BHB.Weight)
    (ht : Tendsto t atTop atTop)
    (hs : ∀ i j, Tendsto (fun n => S w.toHeightWeight (t n) i j) atTop (𝓝 (s i j)))
    (ag : NativeGramAgreement) (p : N→ℚ) :
    (qform H p:ℝ) ≤ form (fun i=>(p i:ℝ)) s (fun i=>(p i:ℝ)) := by
  let x := fun i => (p i:ℝ)
  by_contra! h
  obtain ⟨target,hst,hth⟩ := exists_between h
  have hh : target < ∑ i : Unit,(qform H ((fun _ : Unit => p) i):ℝ) := by simpa using hth
  obtain ⟨a,ha,c,hc,hm⟩ := selected_projection rh w ag (fun _ : Unit => p) hh
  have R : MomentLimit w.toHeightWeight (reward (lin x W) (a ())) c := by simpa [x] using hm
  have e := energy_full rh w.toHeightWeight x
  have lower : c ≤ form x s x := by
    apply le_of_tendsto_of_tendsto ((ordinary_limit R).comp ht) (form_converges rh w.toHeightWeight ht hs x)
    filter_upwards [ht.eventually (summable_eventually R),ht.eventually (summable_eventually e),
      ht.eventually_gt_atTop 1] with n hn he h1
    apply avg_mono _ h1 hn (simple_summable he)
    intro z
    exact reward_le _ _ _ z (ha () _ z)
  linarith only [hst,hc,lower]

#print axioms lower_rat
end JointSmoothStrata
end
