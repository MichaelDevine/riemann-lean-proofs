/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Symmetry of the whole physical marked kernel under an arbitrary external permutation. -/
import FrontierSubsetSymbols
import MixedExternalForms
noncomputable section
open MeasureTheory Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed Distinct67.WPD.MMAux
open scoped BigOperators
namespace FrontierCubature

def side {d:ℕ} (θ:ℝ) (l:Label) (n:ℕ) (S:Finset (Fin d)) (u:Fin d→ℝ):ℝ:=
  ∑i:Fin 4,(allocations l (shared S u) i).2 *
    FrontierMarked.computedFree θ (allocations l (shared S u) i).1 n (shared S u 1) (shared Sᶜ u 1) (shared Sᶜ u 2)

theorem share_reindex {d:ℕ} (e:Equiv.Perm (Fin d)) (S:Finset (Fin d)) (u:Fin d→ℝ):
    shared (e.finsetCongr S) u=shared S (fun i=>u (e i)) := by
  funext p;simp [shared,Equiv.finsetCongr_apply,Finset.sum_map]

theorem ext_reindex {d:ℕ} (θ:ℝ) (l:Label) (n:ℕ) (e:Equiv.Perm (Fin d)) (u:Fin d→ℝ):
    FrontierMarked.externalKernel θ l n (fun i=>u (e i))=FrontierMarked.externalKernel θ l n u := by
  apply Fintype.sum_equiv e.finsetCongr
  intro S
  have co:(e.finsetCongr S)ᶜ=e.finsetCongr Sᶜ:=by
    ext i;simp [Equiv.finsetCongr_apply,Finset.mem_map_equiv]
  have card:(e.finsetCongr S).card=S.card:=Finset.card_map _
  simp only [co,share_reindex,card]

theorem ext_cont {d:ℕ} {θ:ℝ} (ht:0<θ) (l:Label) (n:ℕ):
    Continuous (@FrontierMarked.externalKernel θ d l n) := by
  have mc (S:Finset (Fin d)) (k:ℕ):Continuous (fun u:Fin d→ℝ=>shared S u k):=
    continuous_finsetSum _ (fun i _=>(continuous_apply i).pow k)
  have f (S:Finset (Fin d)) (k:ℕ):Continuous (fun u:Fin d→ℝ=>FrontierMarked.nativeFree θ n (shared S u 1) k):=
    continuous_const.mul ((cutoff_cont (k+(n+1)) ht).comp (mc S 1))
  have pc (S:Finset (Fin d)):Continuous (fun u:Fin d→ℝ=>Pc (X^(n+1)) θ (shared S u 1)):=(Pc_continuous _ _).comp (mc _ _)
  unfold FrontierMarked.externalKernel
  apply continuous_finsetSum;intro S _
  apply continuous_const.mul
  cases l <;> simp [allocations,Fin.sum_univ_succ,FrontierMarked.computedFree] <;> fun_prop (disch:=assumption)

theorem perm_integral {d:ℕ} (e:Equiv.Perm (Fin d)) (c:Fin d→ℕ) (ψ:ℝ) (θ:ℝ) (l:Label) (n:ℕ) :
    (∫ u,cells ψ (fun i=>c (e i)) u*FrontierMarked.externalKernel θ l n u)=
      (∫ u,cells ψ c u*FrontierMarked.externalKernel θ l n u):=by
  let g:=MeasurableEquiv.piCongrLeft (fun _ : Fin d=>ℝ) e
  have hp:=volume_measurePreserving_piCongrLeft (fun _ : Fin d=>ℝ) e
  have hv (u:Fin d→ℝ):g u=(fun i=>u (e.symm i)):=by
    funext i;simpa using MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin d=>ℝ) e u (e.symm i)
  have h:=hp.integral_comp' (fun u=>cells ψ c u*FrontierMarked.externalKernel θ l n u)
  change (∫u,cells ψ c (g u)*FrontierMarked.externalKernel θ l n (g u))=_ at h
  rw [←h]
  apply integral_congr_ae;apply Filter.Eventually.of_forall;intro u
  dsimp only
  rw [hv,ext_reindex]
  congr 1
  apply Fintype.prod_equiv e;intro i;simp

#print axioms perm_integral
end FrontierCubature
end
