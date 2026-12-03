/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramBudgetOrder
import GramBoxSplit
open MeasureTheory Filter Set
open scoped BigOperators Real
noncomputable section
namespace FortyBoxGram.Physical
open Native

def axisPower {d : ℕ} (p : Fin d → ℕ) (x : Fin d → ℝ) := ∏ i,(x i)^(p i)
def axisCut {d : ℕ} (p : Fin d → ℕ) (m : ℕ) (R : ℝ) (x : Fin d → ℝ) :=
  axisPower p x*(if ∑ i,x i≤R then (R-∑ i,x i)^m else 0)

theorem axis_cube {d : ℕ} (p : Fin d → ℕ) (m : ℕ) {θ R : ℝ} (h : R≤θ) :
    (∫ x in cube d θ,axisCut p m R x)=axisMoment p m R := by
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici (fun x hx => hx.1)
  intro x hx
  have hbad : ¬ ∑ i,x i ≤ R := by
    intro hs
    apply hx.2
    refine ⟨hx.1,fun i => ?_⟩
    exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans (hs.trans h)
  simp [axisCut,axisPower,hbad]

theorem grouped_cube {d e f : ℕ} (p : Fin d → ℕ) (q : Fin e → ℕ) (h : Fin f → ℕ)
    (m n : ℕ) {θ : ℝ} (hθ : 0≤θ) :
    groupedAxes p q h m n θ=∫ v in (0:ℝ)..θ,∫ u in cube f θ,∫ y in cube d θ,∫ z in cube e θ,
      axisPower h u*axisCut p m (θ-v-∑ i,u i) y*axisCut q n (θ-v-∑ i,u i) z := by
  unfold groupedAxes
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hθ] at hv
  let R := fun u : Fin f → ℝ => θ-v-∑ i,u i
  let K := fun u : Fin f → ℝ => axisPower h u*(axisMoment p m (R u)*axisMoment q n (R u))
  have outer : (∫ u in Ici (0:Fin f → ℝ), K u)=∫ u in cube f θ,K u := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici (fun _ h => h.1)
    intro u hu
    have hr : ¬0≤R u := by
      intro hr
      apply hu.2
      refine ⟨hu.1,fun i => ?_⟩
      have hi := Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)
      change 0≤θ-v-∑ i,u i at hr
      linarith [hv.1]
    simp [K,axis_all,hr]
  change (∫ u in Ici (0:Fin f → ℝ), K u)=_
  rw [outer]; apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  have hr : R u≤θ := by
    dsimp only [R]
    have hsum : 0≤∑ i,u i := Finset.sum_nonneg fun i _ => hu.1 i
    linarith [hv.1]
  dsimp only [K]
  rw [←axis_cube p m hr,←axis_cube q n hr]
  have one (y : Fin d → ℝ) : (∫ z in cube e θ,axisPower h u*axisCut p m (R u) y*axisCut q n (R u) z)=
      (axisPower h u*axisCut p m (R u) y)*(∫ z in cube e θ,axisCut q n (R u) z) := integral_const_mul _ _
  change _=(∫ y in cube d θ,∫ z in cube e θ,axisPower h u*axisCut p m (R u) y*axisCut q n (R u) z)
  simp_rw [one,integral_mul_const,integral_const_mul]
  ring
end FortyBoxGram.Physical
end
