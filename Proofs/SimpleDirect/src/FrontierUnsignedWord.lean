/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Homogeneity, zero-dimensional word, external permutation normalization. -/
import FrontierExternalSymmetry
import FrontierMarkedTrace
noncomputable section
open MeasureTheory Filter Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed
open scoped BigOperators
namespace FrontierCubature
open FrontierWords
def unsigned {d:ℕ} (l:Label) (n:ℕ) (c:Fin d→ℕ):ℝ :=
  ∫u,cells (psi:ℝ) c u*FrontierMarked.externalKernel (FrontierMixedTable.θ:ℝ) l n u

theorem full_of_orthant {d:ℕ} (c:Fin d→ℕ) (A:(Fin d→ℝ)→ℝ):
  (∫u in Set.Ici 0,cells (psi:ℝ) c u*A u)=∫u,cells (psi:ℝ) c u*A u:=by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have ex : ∃i,¬0≤u i:=by by_contra! h;exact hu h
  obtain ⟨i,hi⟩:=ex
  have hp:0<(psi:ℝ):=by norm_num [psi]
  have nr:u i/(psi:ℝ)∉Set.Ico (left (c i)) (right (c i)):=by
    intro h;have hc:0≤left (c i):=by unfold left;positivity
    have t0:= (le_div_iff₀ hp).mp (hc.trans h.1);simpa using hi (by simpa using t0)
  rw [cells,Finset.prod_eq_zero (Finset.mem_univ i) (show scaled (psi:ℝ) (c i) (u i)=0 by
    simp [scaled,taper,Set.indicator_of_notMem nr]),zero_mul]

theorem perm_orthant {d:ℕ} (c:Fin d→ℕ) (l:Label) (n:ℕ) (e:Equiv.Perm (Fin d)):
  (∫u in Set.Ici 0,cells (psi:ℝ) (fun i=>c (e i)) u*FrontierMarked.externalKernel FrontierMixedTable.θ l n u)=
     unsigned l n c:=(full_of_orthant _ _).trans (perm_integral _ _ _ _ _ _)

theorem perm_average {d:ℕ} (c:Fin d→ℕ) (l:Label) (n:ℕ) (es:List (Equiv.Perm (Fin d))):
    (∫u in Set.Ici 0,(es.map fun e=>cells (psi:ℝ) (fun i=>c (e i)) u).sum*
      FrontierMarked.externalKernel FrontierMixedTable.θ l n u)=(es.length:ℝ)*unsigned l n c:=by
  let A:=@FrontierMarked.externalKernel FrontierMixedTable.θ d l n
  have hc:Continuous A:=ext_cont (by norm_num [FrontierMixedTable.θ,psi]) _ _
  have hp:0<(psi:ℝ):=by norm_num [psi]
  have hi (e:Equiv.Perm (Fin d)):Integrable (fun u=>cells (psi:ℝ) (fun i=>c (e i)) u*A u):=
    cells_integrable hp _ hc
  have un (xs:List (Equiv.Perm (Fin d))) : Integrable (fun u=>(xs.map fun e=>cells (psi:ℝ) (fun i=>c (e i)) u).sum*A u):=by
    induction xs with
    | nil=>simp
    | cons a as ih=>simpa [add_mul,Pi.add_def] using (hi a).add ih
  induction es with
  | nil=>simp
  | cons a as ih=>
    simp only [List.map_cons,List.sum_cons,add_mul]
    rw [integral_add (hi a).integrableOn (un as).integrableOn,perm_orthant,ih]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one];ring

def wordIntegral (l:Label) (n:ℕ) (q:List ℕ):ℝ:=
  ∑ d∈Finset.range (WPB.wordDeg (word q)+1),labelIntegral l (X^(n+1)) (FrontierMixedTable.θ:ℝ) d
    (((word q).kern.dilate (psi:ℝ)).f d)

theorem singleton_value {d:ℕ} (l:Label) (n:ℕ) (q:List ℕ) (hq:q∈words) (hd:q.length=d)
    (K:(Fin d→ℝ)→ℝ) (hs:(word q).kern=Kern.single d K) (c:Fin d→ℕ)
    (es:List (Equiv.Perm (Fin d))) (he:es.length=d.factorial)
    (hK:∀u,(psi:ℝ)⁻¹^d*K (fun i=>u i/(psi:ℝ))=(es.map fun e=>cells (psi:ℝ) (fun i=>c (e i)) u).sum):
    wordIntegral l n q=unsigned l n c:=by
  have hp:0<(psi:ℝ):=by norm_num [psi]
  have ht:0<(FrontierMixedTable.θ:ℝ):=by norm_num [FrontierMixedTable.θ,psi]
  have reg:=WPB.word_kern_dilate_regular (psi:ℝ) hp _ (admissible hq).1
  unfold wordIntegral
  rw [Finset.sum_eq_single d, FrontierMarked.externalIntegral ht l n (reg.reg _)]
  · simp only [hs,Kern.dilate,WPB.WK.single_f_self,hK]
    rw [perm_average,he];field_simp
  · intro k _ hk
    rw [FrontierMarked.externalIntegral ht l n (reg.reg _)]
    simp [hs,Kern.dilate,WPB.WK.single_f_ne _ hk]
  · simp [degree,hd]

theorem rectangle_nonnegative {d:ℕ} (c:Fin d→ℕ) (f g:(Fin d→ℝ)→ℝ) (h:∀t,(∀i,0≤t i)→f t=g t):
    rectangle d c f=rectangle d c g:=by
  induction d with
  | zero=>exact h 0 (fun i=>Fin.elim0 i)
  | succ d ih=>
    apply intervalIntegral.integral_congr;intro x hx;dsimp only
    congr 1
    apply ih;intro v hv
    apply h;intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · have hl:0≤left (c 0):=by unfold left;positivity
      have hle:left (c 0)≤right (c 0):=by unfold left right;linarith
      rw [Set.uIcc_of_le hle] at hx
      exact hl.trans hx.1
    · exact hv j

def complete {d:ℕ} (l:Label) (n:ℕ) (t:Fin d→ℝ):ℝ:=
  ∑S:Finset (Fin d),(-1:ℝ)^S.card*realPart l (n+1) (fun i=>decide (i∈S)) t

theorem unsigned_complete {d:ℕ} (l:Label) (n:ℕ) (c:Fin d→ℕ):
    unsigned l n c=rectangle d c (complete l n):=by
  rw [unsigned,product_dilate (by norm_num [psi]) _ _ (ext_cont (by norm_num [FrontierMixedTable.θ,psi]) _ _)]
  apply rectangle_nonnegative;intro t ht
  apply Finset.sum_congr rfl;intro S _
  exact congrArg (fun x=>(-1:ℝ)^S.card*x) (part_agrees l n S t ht)

#print axioms unsigned_complete
end FrontierCubature
end
