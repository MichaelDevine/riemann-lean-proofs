/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Closed native kernel after integrating all free primes, before integration
   against the one- or two-letter external box. -/
import MixedMarkAllocation

noncomputable section
open MeasureTheory Distinct67 Polynomial Distinct67.WPD.MMAux
open scoped BigOperators
namespace FortyBoxMarked.Mixed

theorem piece_zero {d : ℕ} (l : Label) (P : Polynomial ℝ) (θ : ℝ) (S : Finset (Fin d)) (u : Fin d→ℝ) :
    pieceMoment l P θ S u 0 =
      Pc P θ (shared S u 1)*((1-shared Sᶜ u 1)^2/2-shared Sᶜ u 2)*markZero l := by
  unfold pieceMoment
  rw [integral_fin0]
  cases l <;> simp [piece,freeMark,markZero,psi,shared]

theorem piece_one {d : ℕ} (l : Label) {P : Polynomial ℝ} (hp : P.eval 0=0) {θ : ℝ}
    (ht : 0<θ) (S : Finset (Fin d)) (u : Fin d→ℝ) (h : ∀i,0≤u i) :
    pieceMoment l P θ S u 1 =
      ∫ t in 0..θ, Pc P θ (shared S u 1+t)*(1-shared Sᶜ u 1-t/2)*markOne l t := by
  have su : 0 ≤ shared S u 1 := Finset.sum_nonneg (fun i _=>pow_nonneg (h i) _)
  unfold pieceMoment
  rw [integral_fin1, ← integral_ind_mul ht.le (fun t h => by rw [Pc_eq_zero hp ht (by linarith),zero_mul,zero_mul])]
  congr 1; funext t
  cases l <;> simp [piece,freeMark,markOne,psi,shared,Fin.sum_univ_one,pow_add] <;> ring_nf <;> simp

theorem piece_two {d : ℕ} (l : Label) (P : Polynomial ℝ) (θ : ℝ) (S : Finset (Fin d)) (u : Fin d→ℝ) :
    pieceMoment l P θ S u 2 =
      ∫ z : ℝ×ℝ, ind z.1*ind z.2*(Pc P θ (shared S u 1+(z.1+z.2))*markTwo l z.1 z.2) := by
  unfold pieceMoment
  rw [integral_fin2]
  congr 1; funext z
  cases l <;> simp [piece,freeMark,markTwo,psi,Fin.prod_univ_two,Fin.sum_univ_two,pow_add] <;> ring_nf <;> simp

theorem total_piece {d : ℕ} (l : Label) (n : ℕ) (S : Finset (Fin d))
    (u : Fin d→ℝ) (hu : ∀i,0≤u i) :
    (∑ r ∈ Finset.range 3, (r.factorial:ℝ)⁻¹ * pieceMoment l (X^(n+1)) (M40Mixed.θ:ℝ) S u r) =
      computedFree l n (shared S u 1) (shared Sᶜ u 1) (shared Sᶜ u 2) := by
  have su : 0 ≤ shared S u 1 := Finset.sum_nonneg (fun i _=>pow_nonneg (hu i) _)
  let θ := (M40Mixed.θ:ℝ)
  have ht : 0<θ := by norm_num [θ,M40Mixed.θ,M40Ordinary.psi]
  have hP : (X^(n+1) : Polynomial ℝ).eval 0=0 := by simp
  rw [← computedFree_eq l n _ _ _ su]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,inv_one,one_mul,piece_zero,piece_one l hP ht S u hu,piece_two,isolatedFree,add_zero]
  norm_num [Nat.factorial]
  exact piece_one l hP ht S u hu

def externalKernel {d : ℕ} (l : Label) (n : ℕ) (u : Fin d→ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1:ℝ)^S.card * ∑ i : Fin 4,
    (allocations l (shared S u) i).2 *
      computedFree (allocations l (shared S u) i).1 n (shared S u 1) (shared Sᶜ u 1) (shared Sᶜ u 2)

theorem markedKernel_native {d : ℕ} (l : Label) (n : ℕ) (u : Fin d→ℝ) (hu : ∀i,0≤u i) :
    markedKernel l (X^(n+1)) (M40Mixed.θ:ℝ) u = externalKernel l n u := by
  let θ := (M40Mixed.θ:ℝ)
  have ht : 0<θ := by norm_num [θ,M40Mixed.θ,M40Ordinary.psi]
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
  rw [total_piece (A S i).1 n S u hu]; dsimp [c,A]; ring

theorem externalIntegral {d : ℕ} (l : Label) (n : ℕ) {K : (Fin d→ℝ)→ℝ} (hK : FnRegular K) :
    labelIntegral l (X^(n+1)) (M40Mixed.θ:ℝ) d K =
      (d.factorial:ℝ)⁻¹ * ∫ u in Set.Ici (0:Fin d→ℝ), K u*externalKernel l n u := by
  rw [labelIntegral_kernel _ (by simp) (by norm_num [M40Mixed.θ,M40Ordinary.psi]) hK]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ici
  intro u hu
  exact congrArg (fun k=>K u*k) (markedKernel_native l n u hu)

#print axioms externalIntegral
end FortyBoxMarked.Mixed
end
