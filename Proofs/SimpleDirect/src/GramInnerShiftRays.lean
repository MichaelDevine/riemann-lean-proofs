/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The ray rule for the genuinely convergent finite-height shifted Dirichlet series. -/
import GramDirichletRays

noncomputable section
open Complex Filter Topology BHB BHB.MT BHB.MTP
open scoped BigOperators
namespace FortyBoxGram.CubicRays

theorem nodes_series (f : ℕ → ℂ → ℂ → ℂ → ℂ → ℂ) (hf : ∀ i, RegularRay (f i))
    {bnd : ℕ → ℝ} (hb : Summable bnd)
    (hmajor : ∀ i (a n b w : ℂ), ‖a‖≤1/50 → ‖n‖≤1/50 → ‖b‖≤1/50 → ‖w‖≤1/50 → ‖f i a n b w‖ ≤ bnd i) :
    let G := fun a n b w => ∑' i, f i a n b w;
    -DDc (1/50) G = diff (ray (1/1000) G) := by
  dsimp only
  let F := fun (T : ℝ) a n b w => ∑ i ∈ Finset.range ⌊T⌋₊, f i a n b w
  have hF (T : ℝ) : RegularRay (F T) := ray_sum _ f (fun i _ => hf i)
  apply nodes_limit (F:=F) (K:=∑' i, bnd i)
  · exact Filter.Eventually.of_forall (fun T => (hF T).1.continuousOn)
  · apply Filter.Eventually.of_forall
    intro T a n b w ha hn hbw hw
    have H i := hmajor i a n b w ha hn hbw hw
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => H i)).trans
      (hb.sum_le_tsum _ (fun i _ => (norm_nonneg _).trans (H i))))
  · intro a n b w ha hn hbw hw
    have hsum := hb.of_norm_bounded (fun i => hmajor i a n b w ha hn hbw hw)
    exact hsum.hasSum.tendsto_sum_nat.comp tendsto_nat_floor_atTop
  · exact Filter.Eventually.of_forall (fun T => (hF T).2 _ _ (by norm_num) (by norm_num))

theorem inner_rule (wt : Weight) {T : ℝ} (hT : 0<T) {k₁ k₂ : ℕ}
    (h1 : 1 ≤ k₁) (h2 : 1 ≤ k₂) (L : ℂ) (hL : 1 ≤ ‖L‖) :
    let G := fun a n b w => innerSh wt.h T k₁ k₂ (a/L) (n/L) (b/L) (w/L);
    -DDc (1/50) G = diff (ray (1/1000) G) := by
  have hk1 : (0 : ℝ) < k₁ := by exact_mod_cast h1
  have hk2 : (0 : ℝ) < k₂ := by exact_mod_cast h2
  have hu : 0 < 2*Real.pi*(k₁:ℝ)/(k₂*T) := by positivity
  let r : ℝ := 1/50
  let h := fun M : ℕ => ((rmean k₂ (M*k₁) * Hsym wt.h (2*Real.pi*((M:ℝ)*k₁/k₂)/T) : ℝ):ℂ)
  let k := (k₂:ℂ)/(k₁:ℂ)
  let f := fun (M : ℕ) (a n b w : ℂ) => h M*(k^(w/L)*ash (a/L) (n/L) (b/L) M)
  have hreg M : RegularRay (f M) := ray_scalar (scaled_ash_rays
    (div_ne_zero (SH.natCast_ne_zero_of_pos h2) (SH.natCast_ne_zero_of_pos h1)) L M) (h M)
  let bound := fun M : ℕ => Real.exp (|Real.log ((k₂:ℝ)/k₁)| * r) *
    ((M:ℝ)^3 * (M:ℝ)^(3*r) * |Hsym wt.h ((M:ℝ)*(2*Real.pi*k₁/(k₂*T)))|)
  have hsum : Summable bound := (summable_pow_mul_Hsym wt r hu).mul_left _
  have small (x : ℂ) (hx : ‖x‖ ≤ r) : ‖x/L‖ ≤ r := by
    rw [norm_div]; exact (div_le_self (norm_nonneg _) hL).trans hx
  have hmajor (M : ℕ) (a n b w : ℂ) (ha : ‖a‖≤r) (hn : ‖n‖≤r) (hb : ‖b‖≤r) (hw : ‖w‖≤r) : ‖f M a n b w‖ ≤ bound M := by
    have hs := SH.norm_term_le wt T k₁ k₂ (by norm_num [r] : 0 ≤ r) (small _ ha) (small _ hn) (small _ hb) M
    have hk := SH.norm_ratio_cpow_le h1 h2 (small _ hw)
    have e : f M a n b w = k^(w/L)*(ash (a/L) (n/L) (b/L) M*h M) := by dsimp [f]; ring
    rw [e,norm_mul]
    exact mul_le_mul hk hs (norm_nonneg _) (Real.exp_pos _).le
  have E : (fun a n b w : ℂ => innerSh wt.h T k₁ k₂ (a/L) (n/L) (b/L) (w/L)) =
      fun a n b w => ∑' M, f M a n b w := by
    funext a n b w
    unfold innerSh
    rw [← tsum_mul_left]
    apply tsum_congr
    intro M
    dsimp [f,h,k]; ring
  dsimp only
  rw [E]
  exact nodes_series f hreg hsum hmajor

#print axioms inner_rule
end FortyBoxGram.CubicRays
end
