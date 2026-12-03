/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Shared/free mark allocation in the actual reflected trace, including
   distinct-prime subtraction when both marks have the same exponent. -/
import MixedMarkedScalar

noncomputable section
open MeasureTheory Distinct67 Distinct67.WPD.MMAux
open scoped BigOperators
namespace FortyBoxMarked.Mixed

def shared {d : ℕ} (S : Finset (Fin d)) (u : Fin d → ℝ) (p : ℕ) := ∑ i ∈ S, (u i)^p
def freeMark {r : ℕ} (l : Label) (v : Fin r → ℝ) : ℝ :=
  match l with
  | .empty => 1
  | .one a => ∑ j,(v j)^(a+1)
  | .two a b => (∑ j,(v j)^(a+1))*(∑ j,(v j)^(b+1))-∑ j,(v j)^((a+1)+(b+1))

def allocations (l : Label) (H : ℕ → ℝ) : Fin 4 → Label×ℝ :=
  match l with
  | .empty => ![(.empty,1),(.empty,0),(.empty,0),(.empty,0)]
  | .one a => ![(.empty,H (a+1)),(.one a,1),(.empty,0),(.empty,0)]
  | .two a b => ![(.empty,H (a+1)*H (b+1)-H ((a+1)+(b+1))),
      (.one b,H (a+1)),(.one a,H (b+1)),(.two a b,1)]

theorem marked_split {d r : ℕ} (S : Finset (Fin d)) (l : Label) (u : Fin d → ℝ) (v : Fin r → ℝ) :
    markAt l S u v = ∑ i : Fin 4, (allocations l (shared S u) i).2 *
      freeMark (allocations l (shared S u) i).1 v := by
  cases l <;> simp [allocations,shared,freeMark,markAt,powerSum,Fin.sum_univ_succ] <;> ring

theorem freeMark_cont (l : Label) (r : ℕ) : Continuous (@freeMark r l) := by
  cases l <;> unfold freeMark <;> fun_prop

theorem orthantBox_integrable {r : ℕ} (g : (Fin r→ℝ) → ℝ) (hc : Continuous g)
    {θ : ℝ} (cut : ∀ w : Fin r→ℝ, (∀ i, 0≤w i) → (∃ i, θ<w i) → g w=0) :
    Integrable (fun w => (∏ i, ind (w i))*g w) := by
  let A := Set.Icc (0:Fin r → ℝ) (fun _=>θ)
  have h := hc.continuousOn.integrableOn_Icc (μ:=volume) (a:=(0:Fin r→ℝ)) (b:=(fun _=>θ))
  have e : (fun w => (∏ i,ind (w i))*g w) = A.indicator g := by
    funext w
    by_cases h : w∈A
    · rw [Set.indicator_of_mem h,Finset.prod_eq_one (fun i _ => ind_of_nonneg (h.1 i)),one_mul]
    · rw [Set.indicator_of_notMem h]
      by_cases lo : ∀ i,0≤w i
      · have high : ∃ i,θ<w i := by
          by_contra! k
          exact h ⟨lo,k⟩
        rw [cut _ lo high,mul_zero]
      · push Not at lo
        obtain ⟨i,hi⟩ := lo
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (ind_of_neg hi),zero_mul]
  rw [e]; exact h.integrable_indicator measurableSet_Icc

def piece {d r : ℕ} (l : Label) (P : Polynomial ℝ) (θ : ℝ) (S : Finset (Fin d))
    (u : Fin d→ℝ) (v : Fin r→ℝ) :=
  (∏ j,ind (v j))*(Pc P θ (shared S u 1 + ∑ j,v j) * psi r S u (∑ j,v j) * freeMark l v)

theorem pieceIntegrable {d r : ℕ} (l : Label) {P : Polynomial ℝ} (hp : P.eval 0=0)
    {θ : ℝ} (ht : 0<θ) (S : Finset (Fin d)) (u : Fin d→ℝ) (h : ∀ i,0≤u i) :
    Integrable (@piece d r l P θ S u) := by
  apply orthantBox_integrable (θ:=θ)
  · have hc := Pc_continuous P θ
    have hm := freeMark_cont l r
    cases r with
    | zero => dsimp [psi]; fun_prop
    | succ r => cases r <;> dsimp [psi] <;> fun_prop
  · intro w hw ⟨i,hi⟩
    have total := Finset.single_le_sum (fun j _=>hw j) (Finset.mem_univ i)
    have hs : 0 ≤ shared S u 1 := Finset.sum_nonneg (fun j _=>pow_nonneg (h j) _)
    rw [Pc_eq_zero hp ht (by linarith),zero_mul,zero_mul]

def pieceMoment {d : ℕ} (l : Label) (P : Polynomial ℝ) (θ : ℝ) (S : Finset (Fin d))
    (u : Fin d→ℝ) (r : ℕ) := ∫ v : Fin r→ℝ, piece l P θ S u v

theorem fiber_allocation {d : ℕ} (l : Label) {P : Polynomial ℝ} (hp : P.eval 0=0)
    {θ : ℝ} (ht : 0<θ) (r : ℕ) (u : Fin d→ℝ) (hu : ∀ i,0≤u i) :
    freeFiber l P θ r u = ∑ S : Finset (Fin d), (-1:ℝ)^S.card *
       ∑ i : Fin 4, (allocations l (shared S u) i).2 *
         pieceMoment (allocations l (shared S u) i).1 P θ S u r := by
  let A := fun S => allocations l (shared S u)
  let F := fun (S : Finset (Fin d)) (i : Fin 4) (v : Fin r→ℝ) =>
    (A S i).2*piece (A S i).1 P θ S u v
  have hi (S : Finset (Fin d)) (i : Fin 4) : Integrable (F S i) := (pieceIntegrable _ hp ht S u hu).const_mul _
  have hS (S : Finset (Fin d)) : Integrable (fun v => ∑ i : Fin 4, F S i v) := integrable_finsetSum _ (fun i _ => hi S i)
  have expand (v : Fin r→ℝ) :
      (∏ i,ind (v i))*weightedHr l P θ u v =
        ∑ S : Finset (Fin d), (-1:ℝ)^S.card * ∑ i : Fin 4,F S i v := by
    unfold weightedHr
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [marked_split,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [F,A,piece,shared]; ring
  unfold freeFiber
  simp_rw [expand]
  rw [integral_finsetSum _ (fun S _ => (hS S).const_mul _)]
  simp_rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi _ i)]
  simp [F,A,pieceMoment,integral_const_mul]

#print axioms fiber_allocation
end FortyBoxMarked.Mixed
end
