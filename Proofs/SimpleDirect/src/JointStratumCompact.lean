/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Compactness of the actual simple-index word Gram matrices. -/
import JointSmoothStrata

noncomputable section
open Filter Topology Distinct67 FortyBoxProjection
open scoped BigOperators
namespace JointSmoothStrata

private theorem bound_cell (x y : ℂ) : |(x*star y).re| ≤ ‖x‖^2+‖y‖^2 := by
  have h := Complex.abs_re_le_norm (x*star y)
  rw [norm_mul,norm_star] at h
  nlinarith only [h,sq_nonneg (‖x‖-‖y‖),sq_nonneg ‖x‖,sq_nonneg ‖y‖]

private theorem energy_limit (rh : RiemannHypothesis) (w : TMA.HeightWeight) (i : M40FullTable.N) :
    MomentLimit w (energy (W i)) (M40FullTable.O i i:ℝ) := by
  rw [energy_eq]
  exact FortyBoxPhysicalWords.selected_ordinary_RH rh w i i

theorem S_bounded (rh : RiemannHypothesis) (w : TMA.HeightWeight) (i j : M40FullTable.N) :
    ∀ᶠ T : ℝ in atTop, |S w T i j| ≤ (M40FullTable.O i i:ℝ)+(M40FullTable.O j j:ℝ)+2 := by
  let g := simplePart (dot (W i) (W j))
  let h : Obs := fun T z => energy (W i) T z + energy (W j) T z
  have hm := (energy_limit rh w i).add (energy_limit rh w j)
  have hsum := summable_eventually (FortyBoxPhysicalWords.selected_ordinary_RH rh w i j)
  have hl := ordinary_limit hm
  filter_upwards [summable_eventually hm, hsum,
    hl.eventually (gt_mem_nhds (by linarith :
      (M40FullTable.O i i:ℝ)+(M40FullTable.O j j:ℝ)<(M40FullTable.O i i:ℝ)+(M40FullTable.O j j:ℝ)+2)),
    eventually_gt_atTop (1:ℝ)] with T hh hs hup ht
  have hg : Summable (term w g T) := simple_summable hs
  have point (z : Zero) : |term w g T z| ≤ term w h T z := by
    unfold term
    rw [abs_mul,abs_of_nonneg (TMA.cw_nonneg w T z)]
    apply mul_le_mul_of_nonneg_left _ (TMA.cw_nonneg w T z)
    by_cases hz : Zeta23.zeroMult z=1
    · simpa [g,h,simplePart,gate,hz,dot,energy] using bound_cell (W i T z) (W j T z)
    · simp [g,h,simplePart,gate,hz,energy]; positivity
  have upper := hg.tsum_le_tsum (fun z => (le_abs_self _).trans (point z)) hh
  have lower := hg.neg.tsum_le_tsum (fun z => (neg_le_abs _).trans (point z)) hh
  rw [tsum_neg] at lower
  change avg w h T < _ at hup
  change |(∑' z,term w g T z)/mass w T| ≤ _
  rw [abs_div,abs_of_pos (mass_pos w ht)]
  apply le_trans _ hup.le
  apply div_le_div_of_nonneg_right _ (mass_pos w ht).le
  exact abs_le.mpr ⟨by linarith,upper⟩


abbrev NN := M40FullTable.N → M40FullTable.N → ℝ

theorem extract (rh : RiemannHypothesis) (w : TMA.HeightWeight) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) :
    ∃ (s : NN) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i j, Tendsto (fun n => S w (t (φ n)) i j) atTop (𝓝 (s i j)) := by
  let b : NN := fun i j => (M40FullTable.O i i:ℝ)+(M40FullTable.O j j:ℝ)+2
  have h : ∀ᶠ T : ℝ in atTop, ∀ i j, |S w T i j| ≤ b i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => S_bounded rh w i j
  have hb : ∀ᶠ n : ℕ in atTop, S w (t n) ∈ Set.Icc (-b) b := by
    filter_upwards [ht.eventually h] with n hn
    exact ⟨fun i j => (abs_le.mp (hn i j)).1,fun i j => (abs_le.mp (hn i j)).2⟩
  obtain ⟨s,_,φ,hφ,hs⟩ := (isCompact_Icc (a := -b) (b := b)).tendsto_subseq' hb.frequently
  exact ⟨s,φ,hφ,fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hs i) j⟩

#print axioms extract
end JointSmoothStrata
end
