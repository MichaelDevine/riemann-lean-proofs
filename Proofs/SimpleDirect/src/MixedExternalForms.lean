/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   External marked kernel at one and two ordinary prime coordinates. -/
import MixedMarkedKernelFormula
import MixedPhysicalPairTable

noncomputable section
open MeasureTheory Distinct67 Polynomial Distinct67.WPD.MMAux
open scoped BigOperators
namespace FortyBoxMarked.Mixed

def subsetValue (l : Label) (H : ℕ→ℝ) (n : ℕ) (s v z : ℝ) :=
  ∑ i : Fin 4, (allocations l H i).2 * computedFree (allocations l H i).1 n s v z

def formOne (l : Label) (n : ℕ) (x : ℝ) :=
  subsetValue l (fun _=>0) n 0 x (x^2) - subsetValue l (fun p=>x^p) n x 0 0

def formTwo (l : Label) (n : ℕ) (x y : ℝ) :=
  subsetValue l (fun _=>0) n 0 (x+y) (x^2+y^2) -
  subsetValue l (fun p=>x^p) n x y (y^2) - subsetValue l (fun p=>y^p) n y x (x^2) +
  subsetValue l (fun p=>x^p+y^p) n (x+y) 0 0

theorem shared_empty {d : ℕ} (u : Fin d→ℝ) : shared ∅ u = fun _=>0 := by funext p; simp [shared]
theorem shared_one (x : ℝ) : shared Finset.univ (fun _ : Fin 1=>x) = fun p=>x^p := by
  funext p; simp [shared]
theorem shared_at {d : ℕ} (i : Fin d) (u : Fin d→ℝ) : shared {i} u = fun p=>(u i)^p := by
  funext p; simp [shared]
theorem shared_both (u : Fin 2→ℝ) : shared Finset.univ u = fun p=>(u 0)^p+(u 1)^p := by
  funext p; simp [shared,Fin.sum_univ_two]

theorem external_one (l : Label) (n : ℕ) (x : ℝ) :
    externalKernel l n (fun _ : Fin 1 => x) = formOne l n x := by
  have E : (Finset.univ : Finset (Finset (Fin 1))) = {∅,Finset.univ} := by decide
  have h : (∅:Finset (Fin 1)) ≠ Finset.univ := by decide
  simp only [externalKernel,E,Finset.sum_insert (Finset.notMem_singleton.mpr h),Finset.sum_singleton,
    Finset.card_empty,Finset.card_univ,Fintype.card_fin,pow_zero,pow_one,one_mul,neg_one_mul,
    Finset.compl_empty,Finset.compl_univ,shared_empty,shared_one,shared,Finset.sum_empty,Fin.sum_univ_one,formOne,subsetValue]
  ring

theorem external_two (l : Label) (n : ℕ) (x y : ℝ) :
    externalKernel l n (Fin.cons x (Fin.cons (α:=fun _ : Fin 1 => ℝ) y finZeroElim)) = formTwo l n x y := by
  have E : (Finset.univ:Finset (Finset (Fin 2))) = {∅,{0},{1},Finset.univ} := by decide
  have hc0 : ({0}:Finset (Fin 2))ᶜ = {1} := by decide
  have hc1 : ({1}:Finset (Fin 2))ᶜ = {0} := by decide
  have h0 : (∅:Finset (Fin 2)) ∉ ({{0},{1},Finset.univ}:Finset (Finset (Fin 2))) := by decide
  have h1 : ({0}:Finset (Fin 2)) ∉ ({{1},Finset.univ}:Finset (Finset (Fin 2))) := by decide
  have h2 : ({1}:Finset (Fin 2)) ∉ ({Finset.univ}:Finset (Finset (Fin 2))) := by decide
  simp only [externalKernel,E,Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h2,
    Finset.sum_singleton,hc0,hc1,Finset.compl_empty,Finset.compl_univ,Finset.card_empty,Finset.card_singleton,
    Finset.card_univ,Fintype.card_fin,formTwo,subsetValue,shared_empty,shared_at,shared_both,shared,Finset.sum_empty,Fin.sum_univ_two]
  simp <;> ring

theorem formTwo_swap (l : Label) (n : ℕ) (x y : ℝ) : formTwo l n x y = formTwo l n y x := by
  unfold formTwo
  rw [add_comm x y,add_comm (x^2) (y^2)]
  have e : (fun p : ℕ=>x^p+y^p) = fun p=>y^p+x^p := funext fun _ => add_comm _ _
  rw [e]; ring

theorem cutoff_cont (n : ℕ) {θ : ℝ} (hθ : 0<θ) : Continuous (fun x=>cutoffPower θ x (n+1)) := by
  unfold cutoffPower
  apply Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
  intro x h; change x=θ at h; rw [h]; simp [hθ.ne']

theorem formTwo_cont (l : Label) (n : ℕ) : Continuous (fun z : ℝ×ℝ => formTwo l n z.1 z.2) := by
  have ht : 0<(M40Mixed.θ:ℝ) := by norm_num [M40Mixed.θ,M40Ordinary.psi]
  have Cf (k : ℕ) : Continuous (nativeFree n · k) :=
    continuous_const.mul (cutoff_cont (k+(n+1)) ht)
  have Cp := Pc_continuous (X^(n+1)) (M40Mixed.θ:ℝ)
  cases l <;> simp [formTwo,subsetValue,allocations,Fin.sum_univ_succ,computedFree] <;> fun_prop (disch:=assumption)

end FortyBoxMarked.Mixed
end
