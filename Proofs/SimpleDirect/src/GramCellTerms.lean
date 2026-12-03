/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPhysicalBetaAtom
import GramJetAllocations
import GramEndpointJets
open MeasureTheory Filter Set Complex BHB.MTP
open scoped BigOperators Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open Native

structure CellTerm (d : ℕ) where
  mass : ℂ
  powers : Fin d → ℕ
  lpow : ℕ
  rpow : ℕ

def CellTerm.point {d : ℕ} (a : CellTerm d) (x : Fin d → ℝ) (R S : ℝ) : ℂ :=
  a.mass*((∏ i,(x i)^(a.powers i):ℝ):ℂ)*(R:ℂ)^a.lpow*(S:ℂ)^a.rpow

def CellTerm.cost {d : ℕ} (a : CellTerm d) (θ : ℝ) (S T : Finset (Fin d)) (b : Fin d → ℕ) : ℂ :=
  a.mass*(budgetCell θ S T (fun i => b i+1+a.powers i) a.lpow a.rpow:ℝ)

theorem CellTerm.point_cont {d : ℕ} (a : CellTerm d) (θ : ℝ) (S T : Finset (Fin d)) :
    Continuous (fun q : (Fin d → ℝ) × ℝ => a.point q.1 (remLog θ S q.1-q.2) (remLog θ T q.1-q.2)) := by
  unfold CellTerm.point remLog; fun_prop

private theorem field_add {d : ℕ} (θ : ℝ) (S T : Finset (Fin d)) (b : Fin d → ℕ)
    (F G : (Fin d → ℝ) → ℝ → ℂ) (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G)) :
    budgetField θ S T b (fun x v => F x v+G x v)=budgetField θ S T b F+budgetField θ S T b G := by
  let V := fun x => max 0 (min (remLog θ S x) (remLog θ T x))
  let w := fun x : Fin d → ℝ => ((∏ i,(max 0 (x i))^(b i+1):ℝ):ℂ)
  have hv : Continuous V := by unfold V remLog; fun_prop
  have hw : Continuous w := by unfold w; fun_prop
  have I (H : (Fin d → ℝ) → ℝ → ℂ) (hh : Continuous (Function.uncurry H)) :
      IntegrableOn (fun x => w x*∫ v in (0:ℝ)..V x,H x v) (cube d θ) := by
    exact (hw.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hh hv)).continuousOn.integrableOn_compact isCompact_Icc
  have J (x : Fin d → ℝ) : (∫ v in (0:ℝ)..V x,F x v+G x v)=(∫ v in (0:ℝ)..V x,F x v)+(∫ v in (0:ℝ)..V x,G x v) :=
    intervalIntegral.integral_add ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  unfold budgetField
  change (∫ x in cube d θ,w x*(∫ v in (0:ℝ)..V x,F x v+G x v))=_
  simp_rw [J,mul_add]
  exact integral_add (I F hF) (I G hG)

theorem terms_cost {d : ℕ} (θ : ℝ) (S T : Finset (Fin d)) (b : Fin d → ℕ) (terms : List (CellTerm d)) :
    budgetField θ S T b (fun x v => (terms.map fun a => a.point x (remLog θ S x-v) (remLog θ T x-v)).sum)=
      (terms.map fun a => a.cost θ S T b).sum := by
  have hc (ts : List (CellTerm d)) : Continuous (fun q : (Fin d → ℝ) × ℝ =>
      (ts.map fun a => a.point q.1 (remLog θ S q.1-q.2) (remLog θ T q.1-q.2)).sum) := by
    induction ts with
    | nil => simpa using (continuous_const : Continuous (fun _ : (Fin d → ℝ) × ℝ => (0:ℂ)))
    | cons a t ih => simpa only [List.map_cons,List.sum_cons,Pi.add_apply] using (a.point_cont θ S T).fun_add ih
  induction terms with
  | nil => simp [budgetField]
  | cons a t ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [field_add _ _ _ _ _ _ (a.point_cont θ S T) (hc t),ih]
    exact congrArg (fun x : ℂ => x+(List.map (fun a : CellTerm d => a.cost θ S T b) t).sum)
      (field_monomial θ S T b a.powers _ a.mass a.lpow a.rpow (fun _ _ _ _ => rfl))

end FortyBoxGram.Physical
end
