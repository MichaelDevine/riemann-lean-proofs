-- Publication contact: Michael Devine | mike@circumjovial.com | https://circumjovial.com
import ZenodoM20Forms

namespace ZenodoM20

private theorem quad_sub {n} (A B : Fin n → Fin n → ℚ) (x : Fin n → ℝ) :
    quad (fun i j => A i j - B i j) x = quad A x - quad B x := by
  simp [quad, sub_mul, Finset.sum_sub_distrib]

/-- The scalar multiplier contributes only at the constant coordinate and its
cross terms. Its off-diagonal coefficient is half its linear coefficient. -/
private def offset {n : Nat} (q l : ℚ) (i j : Fin (n+1)) : ℚ :=
  if i = 0 then (if j = 0 then q else -l) else (if j = 0 then -l else 0)

private theorem quad_offset {n} (q l : ℚ) (x : Fin (n+1) → ℝ) (hx : x 0 = 1) :
    quad (offset q l) x = (q : ℝ) - 2*(l : ℝ)* ∑ j : Fin n, x j.succ := by
  simp only [quad, Fin.sum_univ_succ, offset, ite_true, Fin.succ_ne_zero, ite_false,
    Rat.cast_neg, Rat.cast_zero, hx, mul_one, zero_mul,
    add_zero, ← Finset.mul_sum]
  ring

/-- Discharges the full quadratic lower bound from the two Gram inequalities. -/
theorem global_pointwise_of (hG : Nonneg globalR) (hI : Nonneg imagQ)
    (x : Fin 33 → ℝ) (y : Fin 32 → ℝ) (hx : x 0 = 1) :
    (a : ℝ) ≤ quad realQ x + quad imagQ y := by
  have eq : globalR = fun i j => realQ i j - offset a 0 i j := by
    funext i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [globalR, offset, hi, hj]
  have hg := hG x
  rw [eq, quad_sub, quad_offset _ _ _ hx] at hg
  push_cast at hg
  linarith [hI y]

/-- On the subspace where all 12 real derivative coordinates vanish, the
lower bound uses the same bin ordering as the explicit-formula inequality. -/
theorem local_pointwise_of (hL : Nonneg localR) (hI : Nonneg imagQ)
    (z : Fin 21 → ℝ) (y : Fin 32 → ℝ) (hz : z 0 = 1) :
    (b : ℝ) + (lambda : ℝ)*(1/(h : ℝ)-4-2*∑ j : Fin 20, z j.succ) ≤
      quad (fun i j => realQ (restrictIndex i) (restrictIndex j)) z + quad imagQ y := by
  have eq : localR = fun i j => realQ (restrictIndex i) (restrictIndex j) -
      offset (b+lambda*(1/h-4)) lambda i j := by
    funext i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [localR, offset, hi, hj]
  have hl := hL z
  rw [eq, quad_sub, quad_offset _ _ _ hz] at hl
  push_cast at hl
  linarith [hI y]

/-- Extend a vector by zero along a coordinate embedding. -/
private noncomputable def pad {n m} (e : Fin m → Fin n) (z : Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ k, if e k = i then z k else 0

private theorem sum_pad {n m} (e : Fin m → Fin n) (z : Fin m → ℝ) (f : Fin n → ℝ) :
    ∑ i, f i * pad e z i = ∑ k, f (e k)*z k := by
  simp only [pad, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

private theorem quad_pad {n m} (A : Fin n → Fin n → ℚ) (e : Fin m → Fin n) (z : Fin m → ℝ) :
    quad A (pad e z) = quad (fun i j => A (e i) (e j)) z := by
  unfold quad
  calc
    _ = ∑ i, ∑ k, ((A i (e k) : ℝ)*pad e z i)*z k := by
      exact Finset.sum_congr rfl fun i _ => sum_pad e z (fun j => (A i j : ℝ)*pad e z i)
    _ = ∑ k, ∑ i, ((A i (e k) : ℝ)*z k)*pad e z i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ k, ∑ l, ((A (e l) (e k) : ℝ)*z k)*z l := by
      exact Finset.sum_congr rfl fun k _ => sum_pad e z (fun i => (A i (e k) : ℝ)*z k)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem restrictIndex_injective : Function.Injective restrictIndex := by
  intro i j hij
  have hv := congrArg Fin.val hij
  simp only [restrictIndex] at hv
  apply Fin.ext
  split at hv <;> split at hv <;> omega

/-- Deleting the twelve vanishing real detector coordinates preserves the
quadratic form exactly. Imaginary coordinates need no restriction. -/
theorem quad_restrict (x : Fin 33 → ℝ)
    (hx : ∀ i : Fin 33, 0 < i.val → i.val ≤ 12 → x i = 0) :
    quad realQ x = quad (fun i j => realQ (restrictIndex i) (restrictIndex j))
      (fun i => x (restrictIndex i)) := by
  have he : pad restrictIndex (fun i => x (restrictIndex i)) = x := by
    funext i
    by_cases hi : 0 < i.val ∧ i.val ≤ 12
    · have hne (j : Fin 21) : restrictIndex j ≠ i := by
        intro hji
        have hv := congrArg Fin.val hji
        simp only [restrictIndex] at hv
        split at hv <;> omega
      simp [pad, hne, hx i hi.1 hi.2]
    · obtain ⟨j,hj⟩ : ∃ j, restrictIndex j = i := by
        by_cases hz : i.val = 0
        · exact ⟨0, Fin.ext (by simpa [restrictIndex] using hz.symm)⟩
        · refine ⟨⟨i.val-12, by omega⟩, Fin.ext ?_⟩
          simp only [restrictIndex]
          split <;> omega
      subst i
      simp [pad, restrictIndex_injective.eq_iff]
  have hq := quad_pad realQ restrictIndex (fun i => x (restrictIndex i))
  rwa [he] at hq

end ZenodoM20
