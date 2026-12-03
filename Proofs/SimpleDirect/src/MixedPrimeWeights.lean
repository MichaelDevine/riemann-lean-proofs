/- Michael Devine <mike@circumjovial.com> · https://circumjovial.com
   Prime marks at a shared/free factorization in the reflected moment.
   Apache-2.0. -/
import MarkedLabel
import MarkedPrimeSplitting

noncomputable section
open scoped BigOperators
namespace FortyBoxMarked.Mixed

/-- Sum of powers of the distinct shared and free logarithmic coordinates. -/
def powerSum {d r : ℕ} (S : Finset (Fin d)) (x : Fin d → ℝ) (v : Fin r → ℝ) (j : ℕ) : ℝ :=
  (∑ i ∈ S, (x i)^j) + ∑ i, (v i)^j

def markAt {d r : ℕ} (l : Label) (S : Finset (Fin d)) (x : Fin d → ℝ) (v : Fin r → ℝ) : ℝ :=
  match l with
  | .empty => 1
  | .one a => powerSum S x v (a+1)
  | .two a b => powerSum S x v (a+1)*powerSum S x v (b+1) - powerSum S x v ((a+1)+(b+1))

theorem primePowerSum {d r : ℕ} (S : Finset (Fin d)) (p : Fin d → ℕ) (q : Fin r → ℕ)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hpr : ∀ i, (p i).Prime) (hqr : ∀ j, (q j).Prime) (hd : ∀ i j, p i ≠ q j)
    (L : ℝ) (a : ℕ) :
    (∑ n ∈ ((∏ i ∈ S, p i) * ∏ j, q j).primeFactors, (xp L n)^a) =
      powerSum S (fun i => xp L (p i)) (fun j => xp L (q j)) a := by
  classical
  have factors {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
      (h : Function.Injective f) (h' : ∀ i, (f i).Prime) :
      (∏ i ∈ s, f i).primeFactors = s.image f := by
    have e : (∏ i ∈ s, f i) = ∏ n ∈ s.image f, n := by
      rw [Finset.prod_image (fun a _ b _ eq => h eq)]
    rw [e, Nat.primeFactors_prod]
    intro n hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
    exact h' i
  have dis : Disjoint (S.image p) (Finset.univ.image q) := by
    rw [Finset.disjoint_left]
    intro n hn hm
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
    exact hd i j hj.symm
  rw [Nat.primeFactors_mul (Finset.prod_ne_zero_iff.mpr fun i _ => (hpr i).ne_zero)
    (Finset.prod_ne_zero_iff.mpr fun j _ => (hqr j).ne_zero),
    factors S p hp hpr, factors Finset.univ q hq hqr, Finset.sum_union dis,
    Finset.sum_image (fun i _ j _ h => hp h), Finset.sum_image (fun i _ j _ h => hq h)]
  rfl

/-- Ordered marks exclude the diagonal, including two marks with the same exponent. -/
theorem physical_mark {d r : ℕ} (l : Label) (S : Finset (Fin d)) (p : Fin d → ℕ) (q : Fin r → ℕ)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hpr : ∀ i, (p i).Prime) (hqr : ∀ j, (q j).Prime) (hd : ∀ i j, p i ≠ q j) (L : ℝ) :
    l.weight L ((∏ i ∈ S, p i) * ∏ j, q j) =
      markAt l S (fun i => xp L (p i)) (fun j => xp L (q j)) := by
  have h := primePowerSum S p q hp hq hpr hqr hd L
  cases l with
  | empty => rfl
  | one a => exact h _
  | two a b =>
    let k := (∏ i ∈ S, p i) * ∏ j, q j
    have hdiag := orderedPair_diagonal k.primeFactors (fun n => (xp L n)^(a+1)) (fun n => (xp L n)^(b+1))
    simp only [← pow_add] at hdiag
    change orderedPair k.primeFactors _ _ = _ - _
    apply eq_sub_of_add_eq
    simpa only [← h, k, markAt] using hdiag

end FortyBoxMarked.Mixed
end
