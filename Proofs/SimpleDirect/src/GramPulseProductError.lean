/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramTupleCollision
import GramPhysicalLocalLimit

open scoped BigOperators Nat Real
open Distinct67 BHB.MTP
noncomputable section
namespace FortyBoxGram

theorem product_difference_bound {I : Type*} (s : Finset I) (f g : I → ℂ) (u : I → ℝ)
    {B : ℝ} (hB : 1 ≤ B) (ha : ∀ i ∈ s, ‖f i‖ ≤ B) (hb : ∀ i ∈ s, ‖g i‖ ≤ B)
    (hδ : ∀ i ∈ s, ‖f i-g i‖ ≤ u i) :
    ‖(∏ i ∈ s, f i)-(∏ i ∈ s, g i)‖ ≤ B^s.card*(∑ i ∈ s, u i) := by
  classical
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have ai := ha i (Finset.mem_insert_self i s)
    have di := hδ i (Finset.mem_insert_self i s)
    have gu (j : I) (hj : j ∈ s) := hb j (Finset.mem_insert_of_mem hj)
    have hs := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)) gu
      (fun j hj => hδ j (Finset.mem_insert_of_mem hj))
    have gp : ‖∏ j ∈ s, g j‖ ≤ B^s.card := by
      rw [norm_prod]
      simpa using Finset.prod_le_prod (fun j _ => norm_nonneg (g j)) gu
    have non : 0 ≤ ∑ j ∈ s, u j := Finset.sum_nonneg fun j hj =>
      (norm_nonneg _).trans (hδ j (Finset.mem_insert_of_mem hj))
    have hK : 0 ≤ B^s.card := pow_nonneg hB0 _
    have hi : 0 ≤ u i := (norm_nonneg _).trans di
    rw [Finset.prod_insert his,Finset.prod_insert his,Finset.card_insert_of_notMem his,
      Finset.sum_insert his,pow_succ]
    let F := ∏ j ∈ s, f j
    let G := ∏ j ∈ s, g j
    change ‖f i*F-g i*G‖ ≤ _
    rw [show f i*F-g i*G = f i*(F-G)+(f i-g i)*G by ring]
    calc _ ≤ ‖f i‖*‖F-G‖+‖f i-g i‖*‖G‖ := by
              simpa only [norm_mul] using norm_add_le (f i*(F-G)) ((f i-g i)*G)
         _ ≤ B*(B^s.card*(∑ j ∈ s, u j))+u i*B^s.card :=
              add_le_add (mul_le_mul ai hs (norm_nonneg _) hB0)
                (mul_le_mul di gp (norm_nonneg _) hi)
         _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hi hK) (sub_nonneg.mpr hB)]

/-- Uniform master bound for the accumulated Euler-factor error, applicable
to every retained matching and mask. C controls both bounded phase products
and each one-prime perturbation; the physical tapers have r+2 log powers. -/
theorem pulse_tuple_error {d : ℕ} :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {X L B C : ℝ}, 1 ≤ X → 1 ≤ L → Real.log X ≤ L → 1 ≤ B → 0 ≤ C →
      ∀ (r : Fin d → ℕ) (f g : Fin d → ℕ → ℂ), let S := distinctPrimeTuples d X
      (∀ p ∈ S, ∀ i, ‖f i (p i)‖ ≤ B ∧ ‖g i (p i)‖ ≤ B ∧
        ‖f i (p i)-g i (p i)‖ ≤ C*(1/((p i:ℝ)-1))) →
      (∑ p ∈ S, (∏ i, (Real.log (p i)/L)^(r i+2)/(p i:ℝ))*
        ‖(∏ i, f i (p i))-(∏ i, g i (p i))‖) ≤ (B^d*C)*K/L^2 := by
  obtain ⟨K,hK,hk⟩ := physical_tuple_collision (d:=d)
  refine ⟨K,hK,?_⟩
  intro X L B C hX hL hXL hB hC r f g
  dsimp only
  intro cond
  let S := distinctPrimeTuples d X
  let mass := fun p : Fin d → ℕ => ∏ i, (Real.log (p i)/L)^(r i+2)/(p i:ℝ)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have bound (p : Fin d → ℕ) (hp : p ∈ S) : mass p *
      ‖(∏ i, f i (p i))-(∏ i, g i (p i))‖ ≤ (B^d*C)*(mass p*∑ i, 1/((p i:ℝ)-1)) := by
    have hmp : 0 ≤ mass p := Finset.prod_nonneg fun i _ => div_nonneg
      (pow_nonneg (div_nonneg (Real.log_natCast_nonneg _) hL0) _) (Nat.cast_nonneg _)
    have hh := product_difference_bound Finset.univ (fun i => f i (p i)) (fun i => g i (p i))
      (fun i => C*(1/((p i:ℝ)-1))) hB (fun i _ => (cond p hp i).1)
      (fun i _ => (cond p hp i).2.1) (fun i _ => (cond p hp i).2.2)
    simp only [Finset.card_univ,Fintype.card_fin,←Finset.mul_sum] at hh
    exact (mul_le_mul_of_nonneg_left hh hmp).trans_eq (by ring)
  change (∑ p ∈ S, mass p*_) ≤ _
  calc _ ≤ ∑ p ∈ S, (B^d*C)*(mass p*∑ i, 1/((p i:ℝ)-1)) := Finset.sum_le_sum bound
       _ ≤ (B^d*C)*(K/L^2) := by
            rw [←Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hk hX hL hXL r)
              (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) hC)
       _ = _ := by ring

end FortyBoxGram
end
