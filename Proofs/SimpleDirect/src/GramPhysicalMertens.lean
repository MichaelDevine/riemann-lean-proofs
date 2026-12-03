/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import LocalisedPublic

open MeasureTheory Filter Topology
open Distinct67 Distinct67.WPB.MB
open scoped BigOperators

noncomputable section
namespace FortyBoxGram.Physical

def remLog {d : ℕ} (θ : ℝ) (s : Finset (Fin d)) (x : Fin d → ℝ) : ℝ :=
  θ - ∑ i ∈ s, max 0 (x i)

def primeIntegrand {d : ℕ} (θ : ℝ) (s t : Finset (Fin d)) (r : Fin d → ℕ)
    (A Q : ℝ → ℂ) (K : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ((∏ i, (max 0 (x i))^(r i+1) : ℝ) : ℂ) * K x *
    ∫ v in (0:ℝ)..max 0 (min (remLog θ s x) (remLog θ t x)),
      A (remLog θ s x-v)*Q (remLog θ t x-v)

theorem primeIntegrand_cont {d : ℕ} (θ : ℝ) (s t : Finset (Fin d)) (r : Fin d → ℕ)
    {A Q : ℝ → ℂ} {K : (Fin d → ℝ) → ℂ}
    (hA : Continuous A) (hQ : Continuous Q) (hK : Continuous K) :
    Continuous (primeIntegrand θ s t r A Q K) := by
  have hr (S : Finset (Fin d)) : Continuous (remLog θ S) := by
    unfold remLog
    fun_prop
  unfold primeIntegrand
  refine Continuous.mul (Continuous.mul ?_ hK) ?_
  · fun_prop
  · refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (x : Fin d → ℝ) v => A (remLog θ s x-v)*Q (remLog θ t x-v)) ?_
      (continuous_const.max ((hr s).min (hr t)))
    change Continuous (fun z : (Fin d → ℝ) × ℝ =>
      A (remLog θ s z.1-z.2)*Q (remLog θ t z.1-z.2))
    exact (hA.comp (((hr s).comp continuous_fst).sub continuous_snd)).mul
      (hQ.comp (((hr t).comp continuous_fst).sub continuous_snd))

theorem primeIntegrand_supp {d : ℕ} (θ : ℝ) (s t : Finset (Fin d)) (r : Fin d → ℕ)
    (hcover : ∀ i, i ∈ s ∨ i ∈ t) (A Q : ℝ → ℂ) (K : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) (hx : primeIntegrand θ s t r A Q K x ≠ 0) (i : Fin d) :
    0 ≤ x i ∧ x i ≤ θ := by
  constructor
  · by_contra h
    have he : (max 0 (x i))^(r i+1) = 0 := by simp [max_eq_left (le_of_not_ge h)]
    have hz : (∏ j, (max 0 (x j))^(r j+1) : ℝ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) he
    exact hx (by simp [primeIntegrand,hz])
  · by_contra h
    have hθ := lt_of_not_ge h
    have hf (S : Finset (Fin d)) (hi : i ∈ S) : remLog θ S x ≤ 0 := by
      have hsum : max 0 (x i) ≤ ∑ j ∈ S, max 0 (x j) :=
        Finset.single_le_sum (fun j _ => le_max_left 0 (x j)) hi
      exact sub_nonpos.mpr ((hθ.le.trans (le_max_right _ _)).trans hsum)
    have hm : min (remLog θ s x) (remLog θ t x) ≤ 0 := by
      rcases hcover i with hs|ht
      · exact (min_le_left _ _).trans (hf s hs)
      · exact (min_le_right _ _).trans (hf t ht)
    exact hx (by simp [primeIntegrand,max_eq_left hm])

/-- The actual common-divisor integral after each retained incidence pattern
has the distinct-prime Mertens limit, including d=0. The one-dimensional
projection can be the real or imaginary part. -/
theorem primeIntegrand_mertens {d : ℕ} (θ : ℝ) (s t : Finset (Fin d)) (r : Fin d → ℕ)
    (hcover : ∀ i, i ∈ s ∨ i ∈ t) {A Q : ℝ → ℂ} {K : (Fin d → ℝ) → ℂ}
    (hA : Continuous A) (hQ : Continuous Q) (hK : Continuous K)
    (proj : ℂ → ℝ) (hp : Continuous proj) (hz : proj 0 = 0) :
    let G := fun x => proj (primeIntegrand θ s t r A Q K x)
    Tendsto (fun T : ℝ => (Real.log T)⁻¹^d * msum d G (T^θ) T) atTop
      (nhds (∫ x in Set.Ici (0 : Fin d → ℝ), G x)) := by
  dsimp only
  have hs (x : Fin d → ℝ) (hx : proj (primeIntegrand θ s t r A Q K x) ≠ 0) :
      ∀ i, 0 ≤ x i ∧ x i ≤ θ := by
    apply primeIntegrand_supp θ s t r hcover A Q K x
    intro he
    exact hx (he ▸ hz)
  exact mertens_all d _ (WPA.fnRegular_of_continuous
    (hp.comp (primeIntegrand_cont θ s t r hA hQ hK)) hs) θ (fun x hx i => (hs x hx i).2)

end FortyBoxGram.Physical
end
