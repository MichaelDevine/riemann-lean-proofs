/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The four physical gamma directions at the fixed coefficient radius. -/
import GramPhysicalUnitRays
import GramShapeCoefficient
open MeasureTheory Complex Filter Topology BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def atoms (l r : Label) (i j : ℕ) (θ T : ℝ) (f : ℂ → ℂ → ℂ) :=
  let y := BHB.ymol θ T
  let L := Real.log T
  let s := Finset.Icc 1 ⌊y⌋₊
  ∑ k ∈ s, ∑ t ∈ s, gammaMass (FortyBoxMellin.marked l (i+1) θ) (FortyBoxMellin.marked r (j+1) θ) y L k t *
    f (gammaX L k t) (gammaY L k t)

def jBeam (l r : Label) (i j : ℕ) (θ : ℝ) (a b k : ℂ) :=
  cc (1/1000) 3 (fun z => exp (k*z)*Jshape l r i j θ (a*z) (b*z))

theorem finite_beam (l r : Label) (i j : ℕ) (θ T : ℝ) (a b k : ℂ) :
    cc (1/1000) 3 (fun z => exp (k*z)*gammaGen l r i j θ T (a*z) (b*z)) =
      atoms l r i j θ T (fun x y => (k-a*x-b*y)^3/6) := by
  let y := BHB.ymol θ T
  let L := Real.log T
  let s := Finset.Icc 1 ⌊y⌋₊
  let M := gammaMass (FortyBoxMellin.marked l (i+1) θ) (FortyBoxMellin.marked r (j+1) θ) y L
  let f (u v : ℕ) (z : ℂ) := M u v * exp ((k-a*gammaX L u v-b*gammaY L u v)*z)
  have ef (z : ℂ) : exp (k*z)*gammaGen l r i j θ T (a*z) (b*z) = ∑ u ∈ s, ∑ v ∈ s, f u v z := by
    rw [gamma_finite]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    dsimp only [f]
    rw [mul_left_comm,←exp_add]
    congr 2
    dsimp [L]; ring
  simp_rw [ef]
  have hf (u v : ℕ) : Continuous (f u v) := by unfold f; fun_prop
  have hr : (0:ℝ)<1/1000 := by norm_num
  rw [cc_finset_sum hr 3 s (fun u _ => (continuous_finsetSum _ fun v _ => hf u v).continuousOn)]
  apply Finset.sum_congr rfl
  intro u _
  rw [cc_finset_sum hr 3 s (fun v _ => (hf u v).continuousOn)]
  apply Finset.sum_congr rfl
  intro v _
  dsimp only [f]
  rw [cc_const_mul,cc_exp hr]
  norm_num [Nat.factorial,M,L,y]

theorem j_beam_limit (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) {θ : ℝ} (hθ : 0<θ) (ht : θ≤1) (a b k : ℂ)
    (ha : ‖a‖≤10) (hb : ‖a+b‖≤10) :
    Tendsto (fun T => atoms l r i j θ T (fun x y => (k-a*x-b*y)^3/6)) atTop (𝓝 (jBeam l r i j θ a b k)) := by
  let R : ℝ := 1/100
  let τ : ℝ := 1/1000
  have hR : 0<R := by norm_num [R]
  have hτ : 0<τ := by norm_num [τ]
  have hθR : R*θ≤1/100 := by dsimp [R]; linarith
  obtain ⟨K,hK,hbound⟩ := scaled_cross_bounded rh i j hθ ht hR hθR
  have bounds (z : ℂ) (hz : ‖z‖=τ) : ‖a*z‖≤R ∧ ‖a*z+b*z‖≤R := by
    simp only [←add_mul,norm_mul,hz]
    dsimp [τ,R]; constructor <;> linarith
  simp_rw [←finite_beam]
  apply circle_dominated hτ 3 (K:=Real.exp (‖k‖*τ)*K)
  · apply Eventually.of_forall
    intro T
    simp only [gamma_finite]
    fun_prop
  · filter_upwards [hbound] with T h z hz
    have ⟨u,v⟩ := bounds z hz
    have e := h 0 (a*z+b*z) 0 0 (a*z) (by simp; positivity) v (by simpa using hR.le) (by simpa using hR.le) u l r
    rw [norm_mul]
    apply mul_le_mul _ e (norm_nonneg _) (Real.exp_pos _).le
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    exact (Complex.re_le_norm (k*z)).trans_eq (by rw [norm_mul,hz])
  · intro z hz
    have ⟨u,v⟩ := bounds z hz
    have p := marked_crossSS_complex rh l r hl hr i j hθ ht hR hθR 0 (a*z+b*z) 0 0 (a*z)
      (by simp; positivity) v (by simpa using hR.le) (by simpa using hR.le) u
    rw [gamma_shape l r i j hθ] at p
    exact p.const_mul _

#print axioms j_beam_limit
end FortyBoxGram.Physical
end
