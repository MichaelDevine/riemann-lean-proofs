/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   The equal-degree and adjacent-degree parts of the restricted RH word
   pairing, with the full diagonal and deletion signs. -/
import JointMarginalMoments
import MixedNativeKernels

noncomputable section
open MeasureTheory Distinct67
open scoped BigOperators
namespace FortyBoxPhysicalWords

theorem homogeneous_pair {d : ℕ} (F G : (Fin d→ℝ)→ℝ) :
    pairing (Kern.single d F) (Kern.single d G) =
      (d.factorial:ℝ)⁻¹*∫ u in Set.Ici (0:Fin d→ℝ), (∏ i,u i)*(F u*G u) := by
  have off (r : ℕ) (u : Fin (r+1)→ℝ) : pairT2 (Kern.single d F) (Kern.single d G) r u=0 := by
    unfold pairT2
    by_cases h : r=d
    · have e : r+1≠d := by omega
      simp [WPB.WK.single_f_ne F e,WPB.WK.single_f_ne G e]
    · simp [WPB.WK.single_f_ne F h,WPB.WK.single_f_ne G h]
  unfold pairing
  rw [tsum_eq_single d]
  · simp [pairTerm,pairT1,off,WPB.WK.single_f_self]
  · intro r h
    simp [pairTerm,pairT1,off,WPB.WK.single_f_ne F h]

theorem adjacent_pair {d : ℕ} (F : (Fin d→ℝ)→ℝ) (G : (Fin (d+1)→ℝ)→ℝ) :
    pairing (Kern.single d F) (Kern.single (d+1) G) =
      -(d.factorial:ℝ)⁻¹*∫ u in Set.Ici (0:Fin (d+1)→ℝ), (∏ i,u i)*(F (Fin.init u)*G u) := by
  have diag (r : ℕ) (u : Fin r→ℝ) : pairT1 (Kern.single d F) (Kern.single (d+1) G) r u=0 := by
    by_cases h : r=d
    · have e : r≠d+1 := by omega
      simp [pairT1,WPB.WK.single_f_ne G e]
    · simp [pairT1,WPB.WK.single_f_ne F h]
  have off (r : ℕ) (hr : r≠d) (u : Fin (r+1)→ℝ) : pairT2 (Kern.single d F) (Kern.single (d+1) G) r u=0 := by
    unfold pairT2
    have e : r+1≠d+1 := by omega
    by_cases h : r=d+1
    · have e2 : r+1≠d := by omega
      simp [WPB.WK.single_f_ne F e2,WPB.WK.single_f_ne G e]
    · simp [WPB.WK.single_f_ne G e,WPB.WK.single_f_ne G h]
  unfold pairing
  rw [tsum_eq_single d]
  · simp [pairTerm,diag,pairT2,WPB.WK.single_f_ne F (Nat.succ_ne_self d),WPB.WK.single_f_self]
  · intro r h
    simp [pairTerm,diag,off r h]

private theorem orthantMeasure (d : ℕ) :
    (volume : Measure (Fin d→ℝ)).restrict (Set.Ici 0) =
      Measure.pi (fun _ : Fin d=>(volume:Measure ℝ).restrict (Set.Ici 0)) := by
  have e : Set.Ici (0:Fin d→ℝ) = Set.univ.pi (fun _ : Fin d => Set.Ici (0:ℝ)) := by
    ext x; simp [Set.mem_Ici,Pi.le_def]
  rw [e]; exact Measure.restrict_pi_pi _ _

def tensor2 (f g : ℝ→ℝ) (u : Fin 2→ℝ) := f (u 0)*g (u 1)

theorem tensor2_int {f g : ℝ→ℝ} (hf : Integrable f) (hg : Integrable g) :
    IntegrableOn (tensor2 f g) (Set.Ici (0:Fin 2→ℝ)) := by
  let F : Fin 2 → ℝ→ℝ := ![f,g]
  have h (i : Fin 2) : Integrable (F i) ((volume:Measure ℝ).restrict (Set.Ici 0)) := by
    fin_cases i
    · exact hf.restrict
    · exact hg.restrict
  unfold IntegrableOn
  rw [orthantMeasure]
  unfold tensor2
  simpa only [Fin.prod_univ_two,F,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons] using Integrable.fintype_prod h

theorem tensor2_eval (f g : ℝ→ℝ) :
    (∫ u in Set.Ici (0:Fin 2→ℝ), tensor2 f g u) =
    (∫ x in Set.Ici (0:ℝ), f x)*(∫ y in Set.Ici (0:ℝ),g y) := by
  rw [orthantMeasure]
  simpa only [Fin.prod_univ_two,tensor2,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons] using integral_fintype_prod_eq_prod (μ:=fun _ : Fin 2=>(volume:Measure ℝ).restrict (Set.Ici 0)) ![f,g]

theorem orth1 (f : ℝ→ℝ) :
    (∫ u in Set.Ici (0:Fin 1→ℝ), f (u 0)) = ∫ x in Set.Ici (0:ℝ), f x := by
  rw [orthantMeasure]
  simpa only [Fin.prod_univ_one] using integral_fintype_prod_eq_prod (μ:=fun _ : Fin 1=>(volume:Measure ℝ).restrict (Set.Ici 0)) (fun _ => f)

#print axioms adjacent_pair
#print axioms tensor2_eval
end FortyBoxPhysicalWords
end
