/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The selected ten-bin simple-zero averages and their height windows. -/
import JointStratumForms
import FrontierActualOrdinary
noncomputable section
open Distinct67 Filter Topology FortyBoxProjection
open scoped BigOperators
namespace FrontierClusters

export JointSmoothStrata (Zero Obs mass term avg gate simplePart mass_pos kap_pos ordinary_limit
     summable_eventually simple_summable mean_nonneg avg_sum)
abbrev N := Fin 318
def W (i : N) : FortyBoxProjection.Field := fun T z =>
  (FrontierWords.word (FrontierWords.indexedWord i)).eval (FrontierWords.psi:ℝ) T z
def S (w : TMA.HeightWeight) (T : ℝ) (i j : N) : ℝ :=
    avg w (simplePart (dot (W i) (W j))) T


private theorem bound_cell (x y : ℂ) : |(x*star y).re| ≤ ‖x‖^2+‖y‖^2 := by
  have h := Complex.abs_re_le_norm (x*star y)
  rw [norm_mul,norm_star] at h
  nlinarith only [h,sq_nonneg (‖x‖-‖y‖),sq_nonneg ‖x‖,sq_nonneg ‖y‖]

private theorem energy_limit (rh : RiemannHypothesis) (w : TMA.HeightWeight) (i : N) :
    MomentLimit w (energy (W i)) (FrontierWords.ordinaryAt i i:ℝ) := by
  rw [energy_eq]
  exact FrontierWords.ordinary_RH rh w i i

theorem S_bounded (rh : RiemannHypothesis) (w : TMA.HeightWeight) (i j : N) :
    ∀ᶠ T : ℝ in atTop, |S w T i j| ≤ (FrontierWords.ordinaryAt i i:ℝ)+(FrontierWords.ordinaryAt j j:ℝ)+2 := by
  let g := simplePart (dot (W i) (W j))
  let h : Obs := fun T z => energy (W i) T z + energy (W j) T z
  have hm := (energy_limit rh w i).add (energy_limit rh w j)
  have hsum := summable_eventually (FrontierWords.ordinary_RH rh w i j)
  have hl := ordinary_limit hm
  filter_upwards [summable_eventually hm, hsum,
    hl.eventually (gt_mem_nhds (by linarith :
      (FrontierWords.ordinaryAt i i:ℝ)+(FrontierWords.ordinaryAt j j:ℝ)<(FrontierWords.ordinaryAt i i:ℝ)+(FrontierWords.ordinaryAt j j:ℝ)+2)),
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


abbrev NN := N → N → ℝ

theorem extract (rh : RiemannHypothesis) (w : TMA.HeightWeight) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) :
    ∃ (s : NN) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i j, Tendsto (fun n => S w (t (φ n)) i j) atTop (𝓝 (s i j)) := by
  let b : NN := fun i j => (FrontierWords.ordinaryAt i i:ℝ)+(FrontierWords.ordinaryAt j j:ℝ)+2
  have h : ∀ᶠ T : ℝ in atTop, ∀ i j, |S w T i j| ≤ b i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => S_bounded rh w i j
  have hb : ∀ᶠ n : ℕ in atTop, S w (t n) ∈ Set.Icc (-b) b := by
    filter_upwards [ht.eventually h] with n hn
    exact ⟨fun i j => (abs_le.mp (hn i j)).1,fun i j => (abs_le.mp (hn i j)).2⟩
  obtain ⟨s,_,φ,hφ,hs⟩ := (isCompact_Icc (a := -b) (b := b)).tendsto_subseq' hb.frequently
  exact ⟨s,φ,hφ,fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hs i) j⟩


def cell (i j : N) : Obs := simplePart (dot (W i) (W j))

theorem all_cells (rh : RiemannHypothesis) (w : TMA.HeightWeight) :
    ∀ᶠ T : ℝ in atTop, ∀ i j, Summable (term w (cell i j) T) :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (summable_eventually (FrontierWords.ordinary_RH rh w i j)).mono
      fun _ h => simple_summable h

theorem gram_mean (rh : RiemannHypothesis) (w : TMA.HeightWeight) (x : N → ℝ) :
    ∀ᶠ T : ℝ in atTop,
    avg w (simplePart (energy (lin x W))) T = form x (S w T) x := by
  let v (ij : N×N) := x ij.1*x ij.2
  let f (ij : N×N) := cell ij.1 ij.2
  have eq : simplePart (energy (lin x W)) = fun t z => ∑ ij : N×N, v ij*f ij t z := by
    funext t z
    simp only [simplePart,energy_eq,dot_lin,form,Fintype.sum_prod_type,v,f,cell]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  filter_upwards [all_cells rh w] with T hT
  rw [eq,avg_sum w f v T (fun ij => hT _ _),Fintype.sum_prod_type]
  rfl

theorem form_converges {t : ℕ→ℝ} {s : NN} (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (ht : Tendsto t atTop atTop) (hs : ∀ i j, Tendsto (fun n => S w (t n) i j) atTop (𝓝 (s i j)))
    (x : N→ℝ) :
    Tendsto (fun n => avg w (simplePart (energy (lin x W))) (t n)) atTop (𝓝 (form x s x)) := by
  have H : Tendsto (fun n => form x (S w (t n)) x) atTop (𝓝 (form x s x)) :=
    tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => (hs i j).const_mul _))
  apply H.congr'
  filter_upwards [ht.eventually (gram_mean rh w x)] with n hn
  exact hn.symm


end FrontierClusters
end
