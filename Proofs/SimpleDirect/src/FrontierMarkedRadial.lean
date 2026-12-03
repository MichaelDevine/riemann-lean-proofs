/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Free-prime integration for the marked monomial at arbitrary positive cutoff. -/
import MixedMarkedKernelFormula
noncomputable section
open MeasureTheory Polynomial Distinct67 Distinct67.WPD.MMAux FortyBoxMixedMoments
open FortyBoxMarked FortyBoxMarked.Mixed
open scoped BigOperators
namespace FrontierMarked
def nativeFree (θ : ℝ) (n : ℕ) (s : ℝ) (k : ℕ) :=
  θ^(k+1)*betaCoef k (n+1)*cutoffPower θ s (k+(n+1)+1)

def computedFree (θ : ℝ) (l : Label) (n : ℕ) (s v z : ℝ) : ℝ :=
  match l with
  | .empty => Pc (X^(n+1)) θ s*((1-v)^2/2-z) + (1-v)*nativeFree θ n s 0
  | .one a => (1-v)*nativeFree θ n s (a+1) - (a:ℝ)/(2*((a:ℝ)+2))*nativeFree θ n s (a+2)
  | .two a b => betaCoef (a+1) (b+1)*nativeFree θ n s (a+b+3)

theorem computedFree_eq {θ : ℝ} (ht : 0<θ) (l : Label) (n : ℕ) (s v z : ℝ) (hs : 0 ≤ s) :
    isolatedFree l (fun t=>Pc (X^(n+1)) θ (s+t)) θ v z =
      computedFree θ l n s v z := by
  let P : Polynomial ℝ := X^(n+1)
  let g := fun t : ℝ => Pc P θ (s+t)
  have hP : P.eval 0=0 := by simp [P]
  have hc : Continuous g := Pc_shift_continuous _ _ _
  have hcut : ∀ t, θ ≤ t → g t=0 := fun t h => Pc_eq_zero hP ht (by linarith)
  have rad (k : ℕ) : radialMoment θ g k=nativeFree θ n s k := powerFreeRadial n k ht hs
  change isolatedFree l g θ v z = _
  cases l with
  | empty => rw [isolated_empty hc ht.le hcut,rad]; simp [computedFree,g,P]
  | one a => rw [isolated_one hc ht.le hcut,rad,rad]; rfl
  | two a b => rw [isolated_two hc ht.le hcut,rad]; rfl

theorem total_piece {θ : ℝ} (ht : 0<θ) {d : ℕ} (l : Label) (n : ℕ) (S : Finset (Fin d))
    (u : Fin d→ℝ) (hu : ∀i,0≤u i) :
    (∑ r ∈ Finset.range 3, (r.factorial:ℝ)⁻¹ * pieceMoment l (X^(n+1)) θ S u r) =
      computedFree θ l n (shared S u 1) (shared Sᶜ u 1) (shared Sᶜ u 2) := by
  have su : 0 ≤ shared S u 1 := Finset.sum_nonneg (fun i _=>pow_nonneg (hu i) _)
  have hP : (X^(n+1) : Polynomial ℝ).eval 0=0 := by simp
  rw [← computedFree_eq ht l n _ _ _ su]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,inv_one,one_mul,piece_zero,piece_one l hP ht S u hu,piece_two,isolatedFree,add_zero]
  norm_num [Nat.factorial]

def externalKernel (θ : ℝ) {d : ℕ} (l : Label) (n : ℕ) (u : Fin d→ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1:ℝ)^S.card * ∑ i : Fin 4,
    (allocations l (shared S u) i).2 *
      computedFree θ (allocations l (shared S u) i).1 n (shared S u 1) (shared Sᶜ u 1) (shared Sᶜ u 2)

theorem markedKernel_native {θ : ℝ} (ht : 0<θ) {d : ℕ} (l : Label) (n : ℕ) (u : Fin d→ℝ) (hu : ∀i,0≤u i) :
    markedKernel l (X^(n+1)) θ u = externalKernel θ l n u := by
  let A := fun S => allocations l (shared S u)
  let f := fun r (S : Finset (Fin d)) (i : Fin 4) =>
    (r.factorial:ℝ)⁻¹ * pieceMoment (A S i).1 (X^(n+1)) θ S u r
  let c := fun (S : Finset (Fin d)) (i : Fin 4) => (-1:ℝ)^S.card * (A S i).2
  have left (r : ℕ) : (r.factorial:ℝ)⁻¹ * freeFiber l (X^(n+1)) θ r u =
      ∑ S : Finset (Fin d), ∑ i : Fin 4, c S i * f r S i := by
    rw [fiber_allocation l (by simp) ht r u hu,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S _
    rw [← mul_assoc,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    dsimp [c,A,f]; ring
  unfold markedKernel externalKernel
  change (∑ r ∈ Finset.range 3, (r.factorial:ℝ)⁻¹ * freeFiber l (X^(n+1)) θ r u)=_
  simp_rw [left]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  change c S i*(∑ r ∈ Finset.range 3,(r.factorial:ℝ)⁻¹*pieceMoment (A S i).1 (X^(n+1)) θ S u r)=_
  rw [total_piece ht (A S i).1 n S u hu]; dsimp [c,A]; ring

theorem externalIntegral {θ : ℝ} (ht : 0<θ) {d : ℕ} (l : Label) (n : ℕ) {K : (Fin d→ℝ)→ℝ} (hK : FnRegular K) :
    labelIntegral l (X^(n+1)) θ d K =
      (d.factorial:ℝ)⁻¹ * ∫ u in Set.Ici (0:Fin d→ℝ), K u*externalKernel θ l n u := by
  rw [labelIntegral_kernel _ (by simp) ht hK]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ici
  intro u hu
  exact congrArg (fun k=>K u*k) (markedKernel_native ht l n u hu)

#print axioms externalIntegral
end FrontierMarked
end
