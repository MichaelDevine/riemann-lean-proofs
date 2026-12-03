/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramBoxAxes
open MeasureTheory Filter Set
open scoped BigOperators Real
noncomputable section
namespace FortyBoxGram.Physical
open Native

theorem slice_integrable {a d : ℕ} (θ : ℝ) (S T : Finset (Fin d)) (p : Fin d → ℕ)
    (m n : ℕ) (v : ℝ) (g : (Fin a → ℝ) → (Fin d → ℝ)) (hg : Continuous g) :
    IntegrableOn (fun x => budgetSlice θ S T p m n v (g x)) (cube a θ) := by
  let A := fun x => remLog θ S (g x)
  let B := fun x => remLog θ T (g x)
  have hrem (U : Finset (Fin d)) : Continuous (remLog θ U) := by unfold remLog; fun_prop
  have hA : Continuous A := (hrem S).comp hg
  have hB : Continuous B := (hrem T).comp hg
  let X := {x : Fin a → ℝ | v≤A x ∧ v≤B x}
  have hX : MeasurableSet X := (measurableSet_le measurable_const hA.measurable).inter
    (measurableSet_le measurable_const hB.measurable)
  let F := fun x => (∏ i,(g x i)^(p i))*(A x-v)^m*(B x-v)^n
  have hf : Continuous F := ((continuous_finsetProd _ fun i _ => ((continuous_apply i).comp hg).pow _).mul
    ((hA.sub continuous_const).pow m)).mul ((hB.sub continuous_const).pow n)
  have he (x : Fin a → ℝ) : budgetSlice θ S T p m n v (g x) = X.indicator F x := by
    by_cases h : x∈X
    · rw [indicator_of_mem h,budgetSlice,if_pos (show v≤remLog θ S (g x) ∧ v≤remLog θ T (g x) from h)]
    · rw [indicator_of_notMem h,budgetSlice,if_neg (show ¬(v≤remLog θ S (g x) ∧ v≤remLog θ T (g x)) from h)]
  simp only [he]
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).indicator hX

def join {f d e D : ℕ} (perm : Fin (f+(d+e)) ≃ Fin D) (u : Fin f → ℝ) (y : Fin d → ℝ) (z : Fin e → ℝ) :
    Fin D → ℝ := fun i => Fin.append u (Fin.append y z) (perm.symm i)

theorem budget_grouped_of_layout {f d e D : ℕ} (perm : Fin (f+(d+e)) ≃ Fin D) {θ : ℝ} (hθ : 0≤θ)
    (S T : Finset (Fin D)) (p : Fin D → ℕ) (h : Fin f → ℕ) (l : Fin d → ℕ) (r : Fin e → ℕ)
    (m n : ℕ)
    (layout : ∀ u∈cube f θ, ∀ y∈cube d θ, ∀ z∈cube e θ,
      (∏ i,(join perm u y z i)^(p i)) = axisPower h u*axisPower l y*axisPower r z ∧
      remLog θ S (join perm u y z)=θ-∑ i,u i-∑ i,y i ∧ remLog θ T (join perm u y z)=θ-∑ i,u i-∑ i,z i) :
    budgetCell θ S T p m n = groupedAxes l r h m n θ := by
  rw [budgetCell_slices hθ,grouped_cube l r h m n hθ]
  apply intervalIntegral.integral_congr
  intro v _
  let F := budgetSlice θ S T p m n v
  let g := fun (x : Fin (f+(d+e)) → ℝ) (i : Fin D) => x (perm.symm i)
  have hg : Continuous g := continuous_pi fun i => continuous_apply (perm.symm i)
  have ha (u : Fin f → ℝ) : Continuous (fun t : Fin (d+e) → ℝ => Fin.append u t) := by
    apply continuous_pi; intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using (continuous_const : Continuous (fun _ : Fin (d+e) → ℝ => u i))
    | right i => simpa only [Fin.append_right] using (continuous_apply i : Continuous (fun t : Fin (d+e) → ℝ => t i))
  change (∫ x in cube D θ,F x)=_
  rw [cube_reindex perm θ F]
  change (∫ x in cube (f+(d+e)) θ,F (g x))=_
  rw [split_cube θ _ (slice_integrable θ S T p m n v g hg)]
  apply setIntegral_congr_fun measurableSet_Icc; intro u hu
  change (∫ t in cube (d+e) θ,F (g (Fin.append u t)))=_
  rw [split_cube θ _ (slice_integrable θ S T p m n v (fun t => g (Fin.append u t)) (hg.comp (ha u)))]
  apply setIntegral_congr_fun measurableSet_Icc; intro y hy
  apply setIntegral_congr_fun measurableSet_Icc; intro z hz
  obtain ⟨hwt,hS,hT⟩ := layout u hu y hy z hz
  change budgetSlice θ S T p m n v (join perm u y z)=_
  simp only [budgetSlice,hwt,hS,hT,axisCut]
  have hl : v≤θ-∑ i,u i-∑ i,y i ↔ ∑ i,y i≤θ-v-∑ i,u i := by constructor <;> intro h <;> linarith
  have hr : v≤θ-∑ i,u i-∑ i,z i ↔ ∑ i,z i≤θ-v-∑ i,u i := by constructor <;> intro h <;> linarith
  simp only [hl,hr]
  split_ifs <;> simp_all <;> ring
end FortyBoxGram.Physical
end
