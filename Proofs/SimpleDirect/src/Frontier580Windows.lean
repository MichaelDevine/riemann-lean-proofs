/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   From the 580-word tables to the height windows: the simple-zero Gram clusters of the 580 words,
   the matrix order between the ordinary table, the cluster and the detector projection, the
   structural cones of any admissible block lists, and the price inequality that yields the
   simple-zero floor in both height windows under RH.
   Degree-four companion of `FrontierClusters`, `FrontierClusterConeCore`, `FrontierProjection`,
   `FrontierOrder`, `FrontierWindows` and `FrontierClusterScore`. The detector layer (146 rows)
   is unchanged. The final theorem is parametric in the block lists, the row scale, the trial
   matrix, the remainder matrix and the target. -/
import FrontierOrder
import FrontierWindows
import JointFreeSPrice
import FrontierHomogeneousWords4
import FrontierOrdinary4
import Frontier580Masks
noncomputable section
open Distinct67 Filter Topology FortyBoxProjection Matrix MeasureTheory FrontierWords
open Polynomial FortyBoxMarked FortyBoxMarked.Mixed FortyBoxPhysicalWords FrontierDetectors
open scoped BigOperators Matrix
namespace Frontier580
open JointSmoothStrata (Zero Obs mass term avg gate simplePart mass_pos kap_pos ordinary_limit
  summable_eventually simple_summable avg_sum count_summable)

abbrev Det := Fin 146
abbrev NN4 := N4 → N4 → ℝ

/-! ### The tables on the 580 words -/

/-- The rational ordinary table. -/
def ordinaryAt4 (i j : N4) : ℚ := ordinary4 (indexedWord4 i) (indexedWord4 j)

/-- The rational mixed table of the 146 detectors against the 580 words. -/
def mixedAt4 (i : Det) (j : N4) : ℚ :=
  FrontierMixedTable.mixed (row i).1 (row i).2 (indexedWord4 j)

def W4 (i : N4) : FortyBoxProjection.Field := fun T z =>
  (word (indexedWord4 i)).eval (psi:ℝ) T z

theorem ordinary_RH4_at (rh : RiemannHypothesis) (h : TMA.HeightWeight) (i j : N4) :
    MomentLimit h (dot (W4 i) (W4 j)) (ordinaryAt4 i j:ℝ) :=
  ordinary_RH4 rh h (listed_valid4 (indexedWord4_mem i)) (length_le4 (indexedWord4_mem i))
    (listed_valid4 (indexedWord4_mem j)) (length_le4 (indexedWord4_mem j))

theorem actual_mixedAt4 (rh : RiemannHypothesis) (wt : BHB.Weight) (i : Det) (j : N4) :
    MomentLimit wt.toHeightWeight (dot (FrontierDetectors.detector i) (W4 j)) (mixedAt4 i j:ℝ) := by
  obtain ⟨hm,hp⟩:=FrontierCertifiedMixed.row_facts i
  obtain ⟨e,li⟩:=read_valid _ hm
  have H:=FrontierCubature.actual_mixed_rational4 rh wt _ li ((row i).2-1)
    (listed_valid4 (indexedWord4_mem j)) (length_le4 (indexedWord4_mem j))
  simp only [e,Nat.sub_add_cancel hp] at H
  exact H

theorem indexedWord4_zero : indexedWord4 0=[] :=
  (Frontier580WordCache.entry 0).symm.trans (by decide +kernel)

/-! ### Simple-zero Gram clusters -/

def S4 (w : TMA.HeightWeight) (T : ℝ) (i j : N4) : ℝ :=
    avg w (simplePart (dot (W4 i) (W4 j))) T

private theorem bound_cell (x y : ℂ) : |(x*star y).re| ≤ ‖x‖^2+‖y‖^2 := by
  have h := Complex.abs_re_le_norm (x*star y)
  rw [norm_mul,norm_star] at h
  nlinarith only [h,sq_nonneg (‖x‖-‖y‖),sq_nonneg ‖x‖,sq_nonneg ‖y‖]

private theorem energy_limit (rh : RiemannHypothesis) (w : TMA.HeightWeight) (i : N4) :
    MomentLimit w (energy (W4 i)) (ordinaryAt4 i i:ℝ) := by
  rw [energy_eq]
  exact ordinary_RH4_at rh w i i

theorem S4_bounded (rh : RiemannHypothesis) (w : TMA.HeightWeight) (i j : N4) :
    ∀ᶠ T : ℝ in atTop, |S4 w T i j| ≤ (ordinaryAt4 i i:ℝ)+(ordinaryAt4 j j:ℝ)+2 := by
  let g := simplePart (dot (W4 i) (W4 j))
  let h : Obs := fun T z => energy (W4 i) T z + energy (W4 j) T z
  have hm := (energy_limit rh w i).add (energy_limit rh w j)
  have hsum := summable_eventually (ordinary_RH4_at rh w i j)
  have hl := ordinary_limit hm
  filter_upwards [summable_eventually hm, hsum,
    hl.eventually (gt_mem_nhds (by linarith :
      (ordinaryAt4 i i:ℝ)+(ordinaryAt4 j j:ℝ)<(ordinaryAt4 i i:ℝ)+(ordinaryAt4 j j:ℝ)+2)),
    eventually_gt_atTop (1:ℝ)] with T hh hs hup ht
  have hg : Summable (term w g T) := simple_summable hs
  have point (z : Zero) : |term w g T z| ≤ term w h T z := by
    unfold term
    rw [abs_mul,abs_of_nonneg (TMA.cw_nonneg w T z)]
    apply mul_le_mul_of_nonneg_left _ (TMA.cw_nonneg w T z)
    by_cases hz : Zeta23.zeroMult z=1
    · simpa [g,h,simplePart,gate,hz,dot,energy] using bound_cell (W4 i T z) (W4 j T z)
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

theorem extract4 (rh : RiemannHypothesis) (w : TMA.HeightWeight) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) :
    ∃ (s : NN4) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i j, Tendsto (fun n => S4 w (t (φ n)) i j) atTop (𝓝 (s i j)) := by
  let b : NN4 := fun i j => (ordinaryAt4 i i:ℝ)+(ordinaryAt4 j j:ℝ)+2
  have h : ∀ᶠ T : ℝ in atTop, ∀ i j, |S4 w T i j| ≤ b i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => S4_bounded rh w i j
  have hb : ∀ᶠ n : ℕ in atTop, S4 w (t n) ∈ Set.Icc (-b) b := by
    filter_upwards [ht.eventually h] with n hn
    exact ⟨fun i j => (abs_le.mp (hn i j)).1,fun i j => (abs_le.mp (hn i j)).2⟩
  obtain ⟨s,_,φ,hφ,hs⟩ := (isCompact_Icc (a := -b) (b := b)).tendsto_subseq' hb.frequently
  exact ⟨s,φ,hφ,fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hs i) j⟩

def cell4 (i j : N4) : Obs := simplePart (dot (W4 i) (W4 j))

theorem all_cells4 (rh : RiemannHypothesis) (w : TMA.HeightWeight) :
    ∀ᶠ T : ℝ in atTop, ∀ i j, Summable (term w (cell4 i j) T) :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (summable_eventually (ordinary_RH4_at rh w i j)).mono
      fun _ h => simple_summable h

theorem gram_mean4 (rh : RiemannHypothesis) (w : TMA.HeightWeight) (x : N4 → ℝ) :
    ∀ᶠ T : ℝ in atTop,
    avg w (simplePart (energy (lin x W4))) T = form x (S4 w T) x := by
  let v (ij : N4×N4) := x ij.1*x ij.2
  let f (ij : N4×N4) := cell4 ij.1 ij.2
  have eq : simplePart (energy (lin x W4)) = fun t z => ∑ ij : N4×N4, v ij*f ij t z := by
    funext t z
    simp only [simplePart,energy_eq,dot_lin,form,Fintype.sum_prod_type,v,f,cell4]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  filter_upwards [all_cells4 rh w] with T hT
  rw [eq,avg_sum w f v T (fun ij => hT _ _),Fintype.sum_prod_type]
  rfl

theorem form_converges4 {t : ℕ→ℝ} {s : NN4} (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (ht : Tendsto t atTop atTop) (hs : ∀ i j, Tendsto (fun n => S4 w (t n) i j) atTop (𝓝 (s i j)))
    (x : N4→ℝ) :
    Tendsto (fun n => avg w (simplePart (energy (lin x W4))) (t n)) atTop (𝓝 (form x s x)) := by
  have H : Tendsto (fun n => form x (S4 w (t n)) x) atTop (𝓝 (form x s x)) :=
    tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => (hs i j).const_mul _))
  apply H.congr'
  filter_upwards [ht.eventually (gram_mean4 rh w x)] with n hn
  exact hn.symm

/-! ### Structural cones on a cluster -/

def pairWith4 (M:Matrix N4 N4 ℚ) (s:NN4) := ∑ i,∑ j,(M i j:ℝ)*s i j
def ordinaryR4 (i j:N4) : ℝ := ordinaryAt4 i j

theorem matrix_limit_at4 (rh:RiemannHypothesis) (w:TMA.HeightWeight) (M:Matrix N4 N4 ℚ) :
    MomentLimit w (physicalForm4 M) (pairWith4 M ordinaryR4) :=
  MomentLimit.sum Finset.univ fun i _=>MomentLimit.sum Finset.univ fun j _=>
    (ordinary_RH4_at rh w i j).const_mul (M i j:ℝ)

theorem average_form4 (rh:RiemannHypothesis) (w:TMA.HeightWeight) (M:Matrix N4 N4 ℚ) :
    ∀ᶠ T : ℝ in atTop,avg w (simplePart (physicalForm4 M)) T=pairWith4 M (S4 w T) := by
  let f:=fun (p:N4×N4)=>simplePart (dot (W4 p.1) (W4 p.2))
  let a:=fun (p:N4×N4)=>(M p.1 p.2:ℝ)
  have eq:simplePart (physicalForm4 M)=fun T z=>∑ p:N4×N4,a p*f p T z := by
    funext T z
    simp only [simplePart,physicalForm4,Fintype.sum_prod_type,a,f,dot,W4,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  have hh : ∀ᶠ T:ℝ in atTop,∀ p:N4×N4,Summable (term w (f p) T) :=
    eventually_all.mpr fun p=>(summable_eventually (ordinary_RH4_at rh w p.1 p.2)).mono
      (fun _ h=>simple_summable h)
  filter_upwards [hh] with T h
  rw [eq,avg_sum w f a T h,Fintype.sum_prod_type]
  rfl

theorem simple_cluster4 {t:ℕ→ℝ} {s:NN4} (rh:RiemannHypothesis) (w:TMA.HeightWeight)
    (ht:Tendsto t atTop atTop)
    (hs:∀ i j,Tendsto (fun n=>S4 w (t n) i j) atTop (𝓝 (s i j))) (M:Matrix N4 N4 ℚ) :
    Tendsto (fun n=>avg w (simplePart (physicalForm4 M)) (t n)) atTop (𝓝 (pairWith4 M s)) := by
  have h:Tendsto (fun n=>pairWith4 M (S4 w (t n))) atTop (𝓝 (pairWith4 M s)) :=
    tendsto_finsetSum _ (fun i _=>tendsto_finsetSum _ (fun j _=>(hs i j).const_mul _))
  exact h.congr' ((ht.eventually (average_form4 rh w M)).mono (fun _ e=>e.symm))

private theorem subtract_average (w:TMA.HeightWeight) (f g:Obs) (T:ℝ)
    (hf:Summable (term w f T)) (hg:Summable (term w g T)) :
    avg w (fun t z=>f t z-g t z) T=avg w f T-avg w g T := by
  have h:=hf.hasSum.sub hg.hasSum
  have he : (∑' z,term w (fun t z=>f t z-g t z) T z)=(∑' z,term w f T z)-(∑' z,term w g T z) :=
    (h.congr_fun (fun z=>by simp only [term,mul_sub])).tsum_eq
  simp only [avg,he,sub_div]

private theorem nonneg_at {t : ℕ→ℝ} {a : ℝ} {f : Obs} (w:TMA.HeightWeight)
    (h:MomentNonneg w f) (ht:Tendsto t atTop atTop)
    (ha:Tendsto (fun n=>avg w f (t n)) atTop (𝓝 a)) : 0 ≤ a := by
  by_contra! hbad
  have hε : 0 < (-a/2)*w.kap1 := mul_pos (by linarith) (kap_pos w)
  obtain ⟨n,⟨v,hv,hb⟩,hav,htn⟩:=
    ((ht.eventually (h _ hε)).and ((ha.eventually (gt_mem_nhds (by linarith : a < a/2))).and
      (ht.eventually_gt_atTop 1))).exists
  have he : (∑' z,term w f (t n) z)=v := hv.tsum_eq
  change avg w f (t n) < a/2 at hav
  rw [avg,he,div_lt_iff₀ (mass_pos w htn)] at hav
  unfold mass at hav
  linarith only [hav,hb]

/-- Both structural cones of any admissible block lists hold on every cluster. -/
theorem structural_cluster4 {t:ℕ→ℝ} {s:NN4} (rh:RiemannHypothesis) (w:TMA.HeightWeight)
    (D:ℕ) (ys zs:List Block4)
    (hy:∀ b∈ys,admissibleBlock4 b=true) (hz:∀ b∈zs,admissibleBlock4 b=true)
    (ht:Tendsto t atTop atTop)
    (hs:∀ i j,Tendsto (fun n=>S4 w (t n) i j) atTop (𝓝 (s i j))) :
    0 ≤ (∑ i,∑ j,(symmBank4 (assemble4 D 1 ys) i j:ℝ)*s i j) ∧
    0 ≤ (∑ i,∑ j,(symmBank4 (assemble4 D 2 zs) i j:ℝ)*((ordinaryAt4 i j:ℝ)-s i j)) := by
  constructor
  · exact nonneg_at w (selectedY4 rh w D ys hy) ht (simple_cluster4 rh w ht hs _)
  · let Zq:=symmBank4 (assemble4 D 2 zs)
    let f:=physicalForm4 Zq
    have hl:=matrix_limit_at4 rh w Zq
    have hu:Tendsto (fun n=>avg w f (t n)) atTop (𝓝 (pairWith4 Zq ordinaryR4)) :=
      (ordinary_limit hl).comp ht
    have hr:Tendsto (fun n=>avg w (fun T z=>(1-simpleGate z)*f T z) (t n)) atTop
        (𝓝 (pairWith4 Zq ordinaryR4-pairWith4 Zq s)) := by
      apply (hu.sub (simple_cluster4 rh w ht hs Zq)).congr'
      filter_upwards [ht.eventually (summable_eventually hl)] with n hn
      rw [←subtract_average w _ _ _ hn (simple_summable hn)]
      have e:(fun T z=>f T z-simplePart f T z)=fun T z=>(1-simpleGate z)*f T z := by
        funext T z; change f T z-simpleGate z*f T z=_; ring
      rw [e]
    have pos:=nonneg_at w (selectedZ4 rh w D zs hz) ht hr
    simpa only [pairWith4,ordinaryR4,mul_sub,Finset.sum_sub_distrib] using pos

/-! ### Projection onto the detectors -/

def ordinaryM4 : Matrix N4 N4 ℝ := fun i j => ordinaryAt4 i j
def physicalC4 : Matrix Det N4 ℝ := fun i j => mixedAt4 i j
def H4 (C V : Matrix Det N4 ℝ) : Matrix N4 N4 ℝ :=
  C.transpose*V+V.transpose*C-V.transpose*FrontierClusters.gramM*V

theorem words_energy4 (rh : RiemannHypothesis) (w : TMA.HeightWeight) (x : N4→ℝ) :
    MomentLimit w (energy (lin x W4)) (form x ordinaryM4 x) := by
  rw [energy_eq]
  exact lin_moment w x x W4 W4 ordinaryM4 (ordinary_RH4_at rh w)

theorem reward_limit4 (rh : RiemannHypothesis) (w : BHB.Weight) (x : N4→ℝ) (v : Det→ℝ) :
    MomentLimit w.toHeightWeight (reward (lin x W4) (lin v FrontierDetectors.detector))
      (2*form v physicalC4 x - form v FrontierClusters.gramM v) := by
  have hc := lin_moment w.toHeightWeight v x FrontierDetectors.detector W4 physicalC4
    (actual_mixedAt4 rh w)
  have hg := lin_moment w.toHeightWeight v v FrontierDetectors.detector FrontierDetectors.detector
    FrontierClusters.gramM (FrontierDetectors.actual_gram rh w)
  have h := (hc.const_mul 2).add (hg.const_mul (-1))
  rw [show 2*form v physicalC4 x-form v FrontierClusters.gramM v =
      2*form v physicalC4 x + -1*form v FrontierClusters.gramM v by ring]
  apply h.congr
  intro T z
  simp only [reward,dot,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.star_def]
  ring

theorem projection_lower4 (rh : RiemannHypothesis) (w : BHB.Weight) {t:ℕ→ℝ} {s:NN4}
    (ht : Tendsto t atTop atTop)
    (hs : ∀ i j, Tendsto (fun n => S4 w.toHeightWeight (t n) i j) atTop (𝓝 (s i j)))
    (x : N4→ℝ) (v : Det→ℝ) :
    2*form v physicalC4 x-form v FrontierClusters.gramM v ≤ form x s x := by
  have hr := reward_limit4 rh w x v
  have he := words_energy4 rh w.toHeightWeight x
  apply le_of_tendsto_of_tendsto ((ordinary_limit hr).comp ht) (form_converges4 rh w.toHeightWeight ht hs x)
  filter_upwards [ht.eventually (summable_eventually hr), ht.eventually (summable_eventually he),
    ht.eventually_gt_atTop 1] with n hR hE h1
  apply JointSmoothStrata.avg_mono _ h1 hR (simple_summable hE)
  intro z
  exact JointSmoothStrata.reward_le _ _ _ z (FrontierClusters.detector_vanishes v _ z)

theorem fixed_form4 (x : N4→ℝ) (c v : Matrix Det N4 ℝ) :
    form x (H4 c v) x = 2*form (v *ᵥ x) c x -
      form (v *ᵥ x) FrontierClusters.gramM (v *ᵥ x) := by
  simp only [FrontierClusters.form_dot,H4,Matrix.sub_mulVec,Matrix.add_mulVec,dotProduct_sub,dotProduct_add,
     ← Matrix.mulVec_mulVec,FrontierClusters.transpose_dot]
  rw [dotProduct_comm (c *ᵥ x) (v *ᵥ x),
    dotProduct_comm (FrontierClusters.gramM *ᵥ (v *ᵥ x)) (v *ᵥ x)]
  ring

/-! ### Matrix order on a cluster -/

theorem ordinary_transpose4 (rh : RiemannHypothesis) (w : TMA.HeightWeight) :
    ordinaryM4.transpose=ordinaryM4 :=
  FrontierClusters.symmetric_limit w W4 _ (ordinary_RH4_at rh w)

theorem H4_hermitian (rh : RiemannHypothesis) (w:BHB.Weight) (C V : Matrix Det N4 ℝ) :
    (H4 C V).IsHermitian := by
  change (H4 C V).conjTranspose=H4 C V
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [H4,Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_mul,
    Matrix.transpose_transpose,FrontierClusters.gram_transpose rh w,Matrix.mul_assoc]
  rw [add_comm (V.transpose*C)]

theorem pos_of_form4 (m : Matrix N4 N4 ℝ) (hm : m.IsHermitian)
    (hp : ∀ x : N4→ℝ, 0≤form x m x) : m.PosSemidef := by
  refine ⟨hm,?_⟩
  intro x
  calc
    0 ≤ form (fun i=>x i) m (fun i=>x i) := hp _
    _ = _ := by
      rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finsupp.sum_fintype _ _ (fun j => by simp)]
      apply Finset.sum_congr rfl
      intro j _
      simp only [star_trivial]
      ring

theorem S4_symmetric (w : TMA.HeightWeight) (T : ℝ) (i j : N4) : S4 w T i j=S4 w T j i := by
  unfold S4
  rw [dot_symm (W4 i) (W4 j)]

theorem cluster_symmetric4 {t : ℕ→ℝ} {s : NN4} (w : TMA.HeightWeight)
    (hs : ∀ i j, Tendsto (fun n => S4 w (t n) i j) atTop (𝓝 (s i j))) :
    Matrix.IsHermitian (s : Matrix N4 N4 ℝ) := by
  ext i j
  change star (s j i) = s i j
  rw [star_trivial]
  exact tendsto_nhds_unique (hs j i) ((hs i j).congr' (Eventually.of_forall fun n => S4_symmetric w (t n) i j))

theorem form_diff4 (a b : Matrix N4 N4 ℝ) (x : N4→ℝ) : form x (a-b) x = form x a x-form x b x := by
  simp only [form,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem upper4 {t : ℕ→ℝ} {s : NN4} (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (ht : Tendsto t atTop atTop) (hs : ∀ i j, Tendsto (fun n => S4 w (t n) i j) atTop (𝓝 (s i j)))
    (x : N4→ℝ) : form x s x ≤ form x ordinaryM4 x := by
  have H := words_energy4 rh w x
  apply le_of_tendsto_of_tendsto (form_converges4 rh w ht hs x) ((ordinary_limit H).comp ht)
  filter_upwards [ht.eventually (summable_eventually H),ht.eventually_gt_atTop 1] with n hn h1
  apply JointSmoothStrata.avg_mono w h1 (simple_summable hn) hn
  intro z
  by_cases e : Zeta23.zeroMult z=1 <;> simp [simplePart,gate,e,energy]

def asMat4 (s : NN4) : Matrix N4 N4 ℝ := fun i j => s i j

theorem upper_and_projection4 (rh : RiemannHypothesis) (w : BHB.Weight) {t : ℕ→ℝ} {s : NN4}
    (ht : Tendsto t atTop atTop)
    (hs : ∀ i j, Tendsto (fun n => S4 w.toHeightWeight (t n) i j) atTop (𝓝 (s i j)))
    (V : Matrix Det N4 ℝ) :
    Matrix.PosSemidef (ordinaryM4 - asMat4 s : Matrix N4 N4 ℝ) ∧
    Matrix.PosSemidef (asMat4 s - H4 physicalC4 V : Matrix N4 N4 ℝ) := by
  have ss : (asMat4 s).IsHermitian := cluster_symmetric4 w.toHeightWeight hs
  have os : ordinaryM4.IsHermitian := by
    change ordinaryM4.conjTranspose=ordinaryM4
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,ordinary_transpose4 rh w.toHeightWeight]
  constructor
  · apply pos_of_form4 (ordinaryM4 - asMat4 s) (os.sub ss)
    intro x; rw [form_diff4 ordinaryM4 (asMat4 s) x]; exact sub_nonneg.mpr (upper4 rh w.toHeightWeight ht hs x)
  · apply pos_of_form4 (asMat4 s - H4 physicalC4 V) (ss.sub (H4_hermitian rh w _ _))
    intro x; rw [form_diff4 (asMat4 s) (H4 physicalC4 V) x,fixed_form4]
    exact sub_nonneg.mpr (projection_lower4 rh w ht hs x (V *ᵥ x))

/-! ### From clusters to the smoothed simple-zero count -/

theorem word_zero4 (T : ℝ) (z : ℂ) : W4 0 T z = 1 := by
  simp [W4,indexedWord4_zero,FrontierWords.word,Word.eval]

theorem first_entry4 (w : TMA.HeightWeight) (T : ℝ) :
    S4 w T 0 0 = (∑' z : Zero, TMA.cw w.h T z * gate z)/mass w T := by
  unfold S4 avg term simplePart dot
  simp only [word_zero4,star_one,mul_one,Complex.one_re]

theorem smooth_of_clusters4 (rh : RiemannHypothesis) (p : ℝ)
    (h : ∀ (w : BHB.Weight) (t : ℕ→ℝ) (s : NN4), Tendsto t atTop atTop →
      (∀ i j,Tendsto (fun n => S4 w.toHeightWeight (t n) i j) atTop (𝓝 (s i j))) → p ≤ s 0 0) :
    MarkedSimpleWindows.SmoothSimpleLower p := by
  intro w δ hδ
  let ε := δ/w.kap1
  have hk := kap_pos w.toHeightWeight
  have hε : 0 < ε := div_pos hδ hk
  have hl : ∀ᶠ T : ℝ in atTop, p-ε ≤ S4 w.toHeightWeight T 0 0 := by
    by_contra! bad
    have ex (n : ℕ) : ∃ T : ℝ, (n:ℝ)≤T ∧ S4 w.toHeightWeight T 0 0 < p-ε :=
      frequently_atTop.mp bad n
    choose t huge low using ex
    have ht : Tendsto t atTop atTop := tendsto_atTop_mono huge tendsto_natCast_atTop_atTop
    obtain ⟨s,φ,hφ,hs⟩ := extract4 rh w.toHeightWeight ht
    have hi : s 0 0 ≤ p-ε := le_of_tendsto (hs 0 0) (Eventually.of_forall fun n => (low (φ n)).le)
    have lo := h w (t ∘ φ) s (ht.comp hφ.tendsto_atTop) hs
    linarith only [lo,hi,hε]
  filter_upwards [hl,eventually_gt_atTop (1:ℝ)] with T hT ht
  have hmass := mass_pos w.toHeightWeight ht
  have hraw := (le_div_iff₀ hmass).mp ((first_entry4 w.toHeightWeight T) ▸ hT)
  refine ⟨_,(count_summable rh w.toHeightWeight (by linarith : 0<T)).hasSum,?_⟩
  convert hraw using 1
  unfold mass ε
  field_simp [hk.ne']

/-! ### The price inequality -/

def castM4 {I J : Type*} (a : Matrix I J ℚ) : Matrix I J ℝ := fun i j => (a i j:ℝ)
def selector4 : Matrix N4 N4 ℝ := diagonal (fun i => if i=0 then 1 else 0)
/-- The structural matrices of block lists at row scale `D`. -/
def Y4 (D : ℕ) (ys : List Block4) : Matrix N4 N4 ℝ := castM4 (symmBank4 (assemble4 D 1 ys))
def Z4 (D : ℕ) (zs : List Block4) : Matrix N4 N4 ℝ := castM4 (symmBank4 (assemble4 D 2 zs))

theorem selector4_trace (a : Matrix N4 N4 ℝ) : (selector4*a).trace=a 0 0 := by
  simp [selector4,Matrix.trace,Matrix.diag,Matrix.diagonal_mul,ite_mul]

theorem empty_mass4 : ordinaryM4 0 0=1 := by
  have h : ordinary4 [] []=1 := rfl
  simp [ordinaryM4,ordinaryAt4,indexedWord4_zero,h]

theorem trace_symmetric4 (a b : Matrix N4 N4 ℝ) (hb : b.IsHermitian) :
    (a*b).trace=∑ i,∑ j,a i j*b i j := by
  have eq : b.transpose=b := by simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hb
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [show b j i=b i j from congrFun (congrFun eq i) j]

theorem matrix_price4 (o s h y z p : Matrix N4 N4 ℝ) (oo : o 0 0=1)
    (p0 : p.PosSemidef) (m0 : (selector4+z+p-y).PosSemidef)
    (os : (o-s).PosSemidef) (sh : (s-h).PosSemidef)
    (ys : 0 ≤ (y*s).trace) (zr : 0 ≤ (z*(o-s)).trace) :
    1-((selector4+z+p)*o).trace+((selector4+z+p-y)*h).trace ≤ s 0 0 := by
  have pm := FortyBoxJointSpectral.positive_trace_pair _ _ m0 sh
  have pp := FortyBoxJointSpectral.positive_trace_pair _ _ p0 os
  simp only [Matrix.mul_sub,Matrix.trace_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.trace_add,
    selector4_trace,oo] at pm pp zr ⊢
  linarith only [pm,pp,ys,zr]

/-- The degree-four price theorem. For any admissible block lists `ys`, `zs` at row scale `D`,
any trial matrix `v` (146 detectors by 580 words), any positive semidefinite remainder `p` with
`selector + Z + p - Y` positive semidefinite, and any target `q` in `[0, 1]` below the price,
at least the fraction `q` of the zeros is simple in both height windows, under RH. -/
theorem windows_of_price4 (rh : RiemannHypothesis) (D : ℕ) (ys zs : List Block4)
    (hy : ∀ b∈ys,admissibleBlock4 b=true) (hz : ∀ b∈zs,admissibleBlock4 b=true)
    (v : Matrix Det N4 ℝ) (p : Matrix N4 N4 ℝ)
    (hp : p.PosSemidef) (hm : (selector4+Z4 D zs+p-Y4 D ys).PosSemidef)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (price : q ≤
     1-((selector4+Z4 D zs+p)*ordinaryM4).trace+((selector4+Z4 D zs+p-Y4 D ys)*H4 physicalC4 v).trace) :
    MarkedSimpleWindows.WindowFloor q id (fun T => 2*T) ∧
    MarkedSimpleWindows.WindowFloor q (fun _ => 0) id := by
  apply MarkedSimpleWindows.both_windows hq0 hq1
  apply MarkedSimpleWindows.repeatUpper_of_simple rh hq0 hq1
  apply smooth_of_clusters4 rh q
  intro w t s ht hs
  obtain ⟨os,sh⟩ := upper_and_projection4 rh w ht hs v
  obtain ⟨yc,zc⟩ := structural_cluster4 rh w.toHeightWeight D ys zs hy hz ht hs
  apply price.trans (matrix_price4 ordinaryM4 (asMat4 s) _ _ _ _ empty_mass4 hp hm os sh ?_ ?_)
  · rw [trace_symmetric4 (Y4 D ys) (asMat4 s) (cluster_symmetric4 w.toHeightWeight hs)]
    exact yc
  · rw [trace_symmetric4 (Z4 D zs) (ordinaryM4-asMat4 s) os.isHermitian]
    exact zc

#print axioms structural_cluster4
#print axioms upper_and_projection4
#print axioms smooth_of_clusters4
#print axioms windows_of_price4
end Frontier580
end
