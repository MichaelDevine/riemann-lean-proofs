/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Matrix order on the compact limits of simple and repeated zero-index Gram matrices. -/
import FrontierProjection
noncomputable section
open Distinct67 Filter Topology FortyBoxProjection Matrix
open scoped BigOperators Matrix
namespace FrontierClusters

theorem symmetric_limit {I : Type*} (w : TMA.HeightWeight) (f : I→Field) (m : Matrix I I ℝ)
    (hh : ∀ i j, MomentLimit w (dot (f i) (f j)) (m i j)) : m.transpose=m := by
  ext i j
  change m j i = m i j
  apply tendsto_nhds_unique (ordinary_limit (hh j i))
  rw [dot_symm]; exact ordinary_limit (hh i j)

theorem ordinary_transpose (rh : RiemannHypothesis) (w : TMA.HeightWeight) : ordinaryM.transpose=ordinaryM :=
  symmetric_limit w W _ (FrontierWords.ordinary_RH rh w)
theorem gram_transpose (rh : RiemannHypothesis) (w:BHB.Weight) : gramM.transpose=gramM :=
  symmetric_limit w.toHeightWeight FrontierDetectors.detector _ (FrontierDetectors.actual_gram rh w)

theorem H_hermitian (rh : RiemannHypothesis) (w:BHB.Weight) (C V : Matrix D N ℝ) :
    (H C V).IsHermitian := by
  change (H C V).conjTranspose=H C V
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [H,Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_mul,
    Matrix.transpose_transpose,gram_transpose rh w,Matrix.mul_assoc]
  rw [add_comm (V.transpose*C)]

theorem pos_of_form (m : Matrix N N ℝ) (hm : m.IsHermitian)
    (hp : ∀ x : N→ℝ, 0≤form x m x) : m.PosSemidef := by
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

theorem S_symmetric (w : TMA.HeightWeight) (T : ℝ) (i j : N) : S w T i j=S w T j i := by
  unfold S
  rw [dot_symm (W i) (W j)]

theorem cluster_symmetric {t : ℕ→ℝ} {s : NN} (w : TMA.HeightWeight)
    (hs : ∀ i j, Tendsto (fun n => S w (t n) i j) atTop (𝓝 (s i j))) :
    Matrix.IsHermitian (s : Matrix N N ℝ) := by
  ext i j
  change star (s j i) = s i j
  rw [star_trivial]
  exact tendsto_nhds_unique (hs j i) ((hs i j).congr' (Eventually.of_forall fun n => S_symmetric w (t n) i j))

theorem form_diff (a b : Matrix N N ℝ) (x : N→ℝ) : form x (a-b) x = form x a x-form x b x := by
  simp only [form,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem upper {t : ℕ→ℝ} {s : NN} (rh : RiemannHypothesis) (w : TMA.HeightWeight)
    (ht : Tendsto t atTop atTop) (hs : ∀ i j, Tendsto (fun n => S w (t n) i j) atTop (𝓝 (s i j)))
    (x : N→ℝ) : form x s x ≤ form x ordinaryM x := by
  have H := words_energy rh w x
  apply le_of_tendsto_of_tendsto (form_converges rh w ht hs x) ((ordinary_limit H).comp ht)
  filter_upwards [ht.eventually (summable_eventually H),ht.eventually_gt_atTop 1] with n hn h1
  apply JointSmoothStrata.avg_mono w h1 (simple_summable hn) hn
  intro z
  by_cases e : Zeta23.zeroMult z=1 <;> simp [simplePart,gate,e,energy]


def asMat (s : NN) : Matrix N N ℝ := fun i j => s i j

theorem upper_and_projection (rh : RiemannHypothesis) (w : BHB.Weight) {t : ℕ→ℝ} {s : NN}
    (ht : Tendsto t atTop atTop)
    (hs : ∀ i j, Tendsto (fun n => S w.toHeightWeight (t n) i j) atTop (𝓝 (s i j)))
    (V : Matrix D N ℝ) :
    Matrix.PosSemidef (ordinaryM - asMat s : Matrix N N ℝ) ∧
    Matrix.PosSemidef (asMat s - H physicalC V : Matrix N N ℝ) := by
  have ss : (asMat s).IsHermitian := cluster_symmetric w.toHeightWeight hs
  have os : ordinaryM.IsHermitian := by
    change ordinaryM.conjTranspose=ordinaryM
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,ordinary_transpose rh w.toHeightWeight]
  constructor
  · apply pos_of_form (ordinaryM - asMat s) (os.sub ss)
    intro x; rw [form_diff ordinaryM (asMat s) x]; exact sub_nonneg.mpr (upper rh w.toHeightWeight ht hs x)
  · apply pos_of_form (asMat s - H physicalC V) (ss.sub (H_hermitian rh w _ _))
    intro x; rw [form_diff (asMat s) (H physicalC V) x,fixed_form]; exact sub_nonneg.mpr (projection_lower rh w ht hs x (V *ᵥ x))

#print axioms upper_and_projection
end FrontierClusters
end
