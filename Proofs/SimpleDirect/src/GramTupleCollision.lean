/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import LocalisedPublic
import GramOuterCollisions
import GramPrimeBoundary

open scoped BigOperators Nat Real
open Distinct67
noncomputable section
namespace FortyBoxGram

/-- Marked prime tuples of arbitrary dimension: forcing the extra
1/(p−1) denominator on one named axis leaves every other prime summable. -/
theorem tuple_axis_bound {d : ℕ} (X : ℝ) (i : Fin d)
    (w : Fin d → ℕ → ℝ) (v : ℕ → ℝ)
    (hw : ∀ k p, 0≤w k p) (hv : ∀ p, 0≤v p)
    (K E : ℝ) (hK : 0≤K)
    (hM : ∀ k, (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, w k p)≤K)
    (hE : (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, w i p*v p)≤E) :
    (∑ a ∈ distinctPrimeTuples d X, (∏ k, w k (a k))*v (a i)) ≤ E*K^(d-1) := by
  classical
  let S := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  let w' := fun k p => if k=i then w k p*v p else w k p
  have hpos (k p) : 0≤w' k p := by dsimp [w']; split_ifs <;> first | apply mul_nonneg (hw _ _) (hv _) | exact hw _ _
  have he (a : Fin d → ℕ) : (∏ k, w k (a k))*v (a i) = ∏ k, w' k (a k) := by
    rw [←Finset.mul_prod_erase Finset.univ (fun k => w k (a k)) (Finset.mem_univ i),
        ←Finset.mul_prod_erase Finset.univ (fun k => w' k (a k)) (Finset.mem_univ i)]
    have hm : (∏ k ∈ Finset.univ.erase i, w' k (a k)) = ∏ k ∈ Finset.univ.erase i, w k (a k) :=
      Finset.prod_congr rfl fun k hk => if_neg (Finset.mem_erase.mp hk).1
    rw [hm]; simp only [w',if_true]; ring
  have hsum : (∑ a ∈ distinctPrimeTuples d X, ∏ k, w' k (a k)) ≤
      ∏ k, ∑ p ∈ S, w' k p := by
    rw [Finset.prod_univ_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun a _ _ => Finset.prod_nonneg fun k _ => hpos k (a k))
  simp_rw [he]
  refine hsum.trans ?_
  rw [←Finset.mul_prod_erase Finset.univ (fun k => ∑ p ∈ S, w' k p) (Finset.mem_univ i)]
  have hi : ∑ p ∈ S, w' i p ≤ E := by simpa [w',S] using hE
  have ho : (∏ k ∈ Finset.univ.erase i, ∑ p ∈ S, w' k p) ≤ K^(d-1) := by
    calc _ ≤ ∏ k ∈ Finset.univ.erase i, K := Finset.prod_le_prod
              (fun k _ => Finset.sum_nonneg fun p _ => hpos k p)
              (fun k hk => by simpa [w',(Finset.mem_erase.mp hk).1,S] using hM k)
         _ = _ := by simp
  exact mul_le_mul hi ho (Finset.prod_nonneg (fun k _ => Finset.sum_nonneg fun p _ => hpos k p))
    ((Finset.sum_nonneg (fun p _ => hpos i p)).trans hi)

/-- The complete correction from the common-divisor mask, summed over the
arithmetic tuples with the physical b>=2 exponents, is O(L^-2). The same
estimate discards accidental free-free coincidences and Euler denominator
perturbations, which have at least one such extra denominator. -/
theorem physical_tuple_collision {d : ℕ} :
    ∃ K : ℝ, 0≤K ∧ ∀ {X L : ℝ}, 1≤X → 1≤L → Real.log X≤L →
      ∀ r : Fin d → ℕ,
      (∑ a ∈ distinctPrimeTuples d X,
        (∏ k, (Real.log (a k)/L)^(r k+2)/(a k:ℝ)) *
          ∑ i, 1/((a i:ℝ)-1)) ≤ K/L^2 := by
  obtain ⟨C,hC,hm⟩ := prime_mark_mass
  obtain ⟨E,hE,he⟩ := prime_double_denominator
  refine ⟨d*(E*(1+C)^(d-1)),by positivity,?_⟩
  intro X L hX hL hXL r
  have hL0 : 0 < L := by linarith
  let S := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
  let w := fun (k : Fin d) (p : ℕ) => (Real.log p/L)^(r k+2)/(p:ℝ)
  let v := fun p : ℕ => max 0 (1/((p:ℝ)-1))
  have hw (k : Fin d) (p : ℕ) : 0≤w k p := div_nonneg
    (pow_nonneg (div_nonneg (Real.log_natCast_nonneg p) hL0.le) _) (Nat.cast_nonneg p)
  have hv (p : ℕ) : 0≤v p := le_max_left _ _
  have hp (p : ℕ) (h : p.Prime) : v p=1/((p:ℝ)-1) :=
    max_eq_right (one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast h.one_le)))
  have hM (k : Fin d) : (∑ p ∈ S, w k p)≤1+C := by
    have h' := hm hX hL0 hXL (r k+1)
    refine h'.trans ((div_le_iff₀ hL0).mpr ?_)
    calc _ ≤ L+C*L := add_le_add hXL (le_mul_of_one_le_right hC hL)
         _ = _ := by ring
  have hEx (k : Fin d) : (∑ p ∈ S, w k p*v p)≤E/L^2 := by
    apply le_trans (le_of_eq (Finset.sum_congr rfl (fun p hps => ?_))) (he hX hL0 hXL (r k))
    rw [hp p (Finset.mem_filter.mp hps).2]; dsimp only [w]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  have hmain (i : Fin d) := tuple_axis_bound X i w v hw hv (1+C) (E/L^2)
    (by positivity) hM (hEx i)
  calc _ = ∑ a ∈ distinctPrimeTuples d X, ∑ i, (∏ k, w k (a k))*v (a i) := by
              refine Finset.sum_congr rfl fun a hpa => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => congrArg _ (hp _ ((WPB.MB.mem_dpt.mp hpa).1 i).2).symm
       _ ≤ ∑ _i : Fin d, (E/L^2)*(1+C)^(d-1) := by
              rw [Finset.sum_comm]; exact Finset.sum_le_sum fun i _ => hmain i
       _ = _ := by simp; ring

end FortyBoxGram
end
