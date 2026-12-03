/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Convergence of every real quadratic test of the smooth simple stratum. -/
import JointStratumCompact

noncomputable section
open Filter Topology Distinct67 FortyBoxProjection
open scoped BigOperators
namespace JointSmoothStrata
open M40FullTable

theorem avg_sum {I : Type*} [Fintype I] (w : TMA.HeightWeight) (f : I→Obs) (a : I→ℝ) (T : ℝ)
    (hs : ∀ i, Summable (term w (f i) T)) :
    avg w (fun t z => ∑ i,a i*f i t z) T = ∑ i,a i*avg w (f i) T := by
  let v := fun i => (∑' z, term w (f i) T z)
  have termSum : HasSum (fun z : Zero => ∑ i,a i*term w (f i) T z) (∑ i,a i*v i) :=
    hasSum_sum fun i _ => (hs i).hasSum.mul_left (a i)
  have align (z : Zero) : term w (fun t z => ∑ i,a i*f i t z) T z =
      ∑ i,a i*term w (f i) T z := by
    unfold term
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold avg
  rw [(termSum.congr_fun fun z => align z).tsum_eq, Finset.sum_div]
  simp [v,mul_div_assoc]

def cell (i j : N) : Obs := simplePart (dot (W i) (W j))

theorem all_cells (rh : RiemannHypothesis) (w : TMA.HeightWeight) :
    ∀ᶠ T : ℝ in atTop, ∀ i j, Summable (term w (cell i j) T) :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (summable_eventually (FortyBoxPhysicalWords.selected_ordinary_RH rh w i j)).mono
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

#print axioms form_converges
end JointSmoothStrata
end
