/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0. The real reindexing below specializes
   BHB.MTP.DG.sum_multiples from Kristian Muri Knausgård's public Lean source
   knausgard-rh-localised-simple-71338 (Apache-2.0). -/
import MarkedBoundedPhysical

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram
open BHB.MT.SQ

private theorem sum_multiples_real (f : ℕ → ℝ) (N : ℕ) {n : ℕ} (hn0 : 0 < n) :
    ∑ k ∈ Finset.Icc 1 N, (if n ∣ k then f k else 0) = ∑ a ∈ Finset.Icc 1 (N / n), f (n * a) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun a => n * a) (fun k => k / n) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.mul_pos hn0 ha.1, ?_⟩, dvd_mul_right n a⟩
    calc n * a ≤ n * (N / n) := Nat.mul_le_mul_left n ha.2
      _ ≤ N := Nat.mul_div_le N n
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_Icc]
    obtain ⟨⟨hk1, hkN⟩, c, rfl⟩ := hk
    rw [Nat.mul_div_cancel_left c hn0]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos c with h | h
      · subst h
        simp at hk1
      · exact h
    · exact (Nat.le_div_iff_mul_le hn0).mpr (by rw [mul_comm]; exact hkN)
  · intro a _
    exact Nat.mul_div_cancel_left a hn0
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact Nat.mul_div_cancel' hk.2
  · intro a _
    rfl

/-- The exact identity for any tuple of marks placed on the common divisor. -/
theorem outer_required (N D : ℕ) (hD : 0 < D) (F : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, (if D ∣ n then cw n * F n else 0) =
      cw D * ∑ m ∈ (Finset.Icc 1 (N/D)).filter (fun m => Nat.Coprime D m),
        cw m * F (D*m) := by
  rw [sum_multiples_real _ _ hD, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : Nat.Coprime D m
  · rw [if_pos h, cw_mul_of_coprime h]
    ring
  · have hz := cw_eq_zero (fun hs : Squarefree (D*m) => h (Nat.coprime_of_squarefree_mul hs))
    simp [h,hz]

/-- Uniform cost of an accidental common prime in the outer sum. -/
theorem outer_divisibility_cost :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N p : ℕ, p.Prime →
      (∑ n ∈ Finset.Icc 1 N, if p ∣ n then cw n else 0)
        ≤ (C + Real.log N)/((p:ℝ)-1) := by
  obtain ⟨C,hC,_,h⟩ := sum_cw_le
  refine ⟨C,hC,?_⟩
  intro N p hp
  have hN : (Finset.Icc 1 (N/p)).filter (fun m => Nat.Coprime p m) ⊆ Finset.Icc 1 N := by
    intro m hm
    obtain ⟨hm',_⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm').1,
      (Finset.mem_Icc.mp hm').2.trans (Nat.div_le_self N p)⟩
  have hsum : ∑ m ∈ (Finset.Icc 1 (N/p)).filter (fun m => Nat.Coprime p m), cw m ≤
       C + Real.log N :=
    (Finset.sum_le_sum_of_subset_of_nonneg hN (fun m _ _ => cw_nonneg m)).trans (h N)
  have e := outer_required N p hp.pos (fun _ => 1)
  simp only [mul_one] at e
  rw [e, cw_prime hp]
  have hpp : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  calc _ ≤ 1 / ((p:ℝ)-1) * (C + Real.log N) :=
          mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr (sub_nonneg.mpr hpp))
       _ = _ := by ring

end FortyBoxGram
end

