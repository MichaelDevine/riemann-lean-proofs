/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Normalize the actual zero averages for the finite-dimensional frame certificate. -/
import ProjectionUnmaskedPrice
import JointMomentWindows

noncomputable section
open Distinct67 Filter Topology FortyBoxProjection
open scoped BigOperators
namespace JointSmoothStrata
abbrev Zero := Zeta23.zetaZeroConfig.carrier
abbrev Obs := ℝ → ℂ → ℝ
def mass (w : TMA.HeightWeight) (T : ℝ) := w.kap1 * TMA.Dsc T
def term (w : TMA.HeightWeight) (f : Obs) (T : ℝ) (z : Zero) := TMA.cw w.h T z * f T z
def avg (w : TMA.HeightWeight) (f : Obs) (T : ℝ) := (∑' z, term w f T z)/mass w T

theorem kap_pos (w : TMA.HeightWeight) : 0 < w.kap1 := by linarith [BHB.Final.one_le_kap1 w]
theorem mass_pos (w : TMA.HeightWeight) {T : ℝ} (hT : 1<T) : 0 < mass w T := by
  unfold mass TMA.Dsc
  have := kap_pos w
  positivity [Real.log_pos hT]

theorem ordinary_limit {w : TMA.HeightWeight} {f : Obs} {a : ℝ} (h : MomentLimit w f a) :
    Tendsto (avg w f) atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hk := kap_pos w
  filter_upwards [h (ε/2*w.kap1) (by positivity),eventually_gt_atTop (1:ℝ)] with T ⟨v,hv,he⟩ ht
  have hmass := mass_pos w ht
  have he' : |v-a*mass w T| ≤ ε/2 * mass w T := by
    simpa only [mass,mul_assoc,mul_comm,mul_left_comm] using he
  have es : (∑' z, term w f T z) = v := hv.tsum_eq
  rw [Real.dist_eq,avg,es,div_sub', abs_div,abs_of_pos hmass,div_lt_iff₀ hmass]
  · rw [mul_comm (mass w T) a]; nlinarith only [he',mul_pos hε hmass]
  · exact hmass.ne'

theorem summable_eventually {w : TMA.HeightWeight} {f : Obs} {a : ℝ} (h : MomentLimit w f a) :
    ∀ᶠ T : ℝ in atTop, Summable (term w f T) :=
  (h 1 one_pos).mono (fun _ hT => hT.choose_spec.1.summable)

def gate (z : ℂ) : ℝ := if Zeta23.zeroMult z = 1 then 1 else 0
def simplePart (f : Obs) : Obs := fun T z => gate z * f T z

theorem simple_summable {w : TMA.HeightWeight} {f : Obs} {T : ℝ}
    (h : Summable (term w f T)) : Summable (term w (simplePart f) T) := by
  classical
  let s := {z : Zero | Zeta23.zeroMult z = 1}
  have H := h.indicator s
  apply H.congr
  intro z
  by_cases hz : Zeta23.zeroMult z = 1
  · rw [Set.indicator_of_mem (show z∈s from hz)]
    simp [term,simplePart,gate,hz]
  · rw [Set.indicator_of_notMem (show z∉s from hz)]
    simp [term,simplePart,gate,hz]

theorem mean_nonneg {w : TMA.HeightWeight} {f : Obs} {T : ℝ} (ht : 1<T)
    (h : ∀ z : Zero, 0 ≤ f T z) : 0 ≤ avg w f T :=
  div_nonneg (tsum_nonneg fun z => mul_nonneg (TMA.cw_nonneg w T z) (h z)) (mass_pos w ht).le

def S (w : TMA.HeightWeight) (T : ℝ) (i j : M40FullTable.N) : ℝ :=
  avg w (simplePart (dot (W i) (W j))) T

theorem actual_ordinary (rh : RiemannHypothesis) (w : TMA.HeightWeight) (i j : M40FullTable.N) :
    Tendsto (avg w (dot (W i) (W j))) atTop (𝓝 (M40FullTable.O i j:ℝ)) :=
  ordinary_limit (FortyBoxPhysicalWords.selected_ordinary_RH rh w i j)

#print axioms actual_ordinary
end JointSmoothStrata
end
