-- Michael Devine | mike@circumjovial.com | https://circumjovial.com
-- SPDX-License-Identifier: Apache-2.0
import FrontierDistinctFinal5

/-! Counting corollary of the two-window distinct bound in DOI 10.5281/zenodo.24769703.
The finite counting and limiting lemmas are from Devine, DOI 10.5281/zenodo.24639202. -/
noncomputable section
open scoped BigOperators
namespace DevineSimpleFromDistinct

/-- The finite-window counting inequality under RH, with the board's distinct line count. -/
private theorem twice_distinct_le_total_add_simple (hRH : RiemannHypothesis) (a b : ℝ) :
    2 * (Zeta23.N0star a b : ℝ) ≤ (Zeta23.Ncount a b : ℝ) + (Zeta23.Nsimple a b : ℝ) := by
  classical
  let F := (Zeta23.zerosIn_finite a b).toFinset
  have hd : Zeta23.Ndist a b = F.card := by
    unfold Zeta23.Ndist
    have hf : (F : Set ℂ) = Zeta23.zerosIn a b := Set.Finite.coe_toFinset _
    rw [← hf, Set.ncard_coe_finset]
  have hs : Zeta23.Nsimple a b = (F.filter (fun z => Zeta23.zeroMult z = 1)).card := by
    unfold Zeta23.Nsimple
    rw [← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [F]
  have hn : (Zeta23.Ncount a b : ℝ) = ∑ z ∈ F, (Zeta23.zeroMult z : ℝ) := by
    unfold Zeta23.Ncount
    rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite a b), Nat.cast_sum]
  have hsum : (∑ _z ∈ F, (2 : ℝ)) ≤
      ∑ z ∈ F, ((Zeta23.zeroMult z : ℝ) + if Zeta23.zeroMult z = 1 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro z hz
    have hm : 1 ≤ Zeta23.zeroMult z :=
      Zeta23.zetaSeam.one_le_mult z ((Set.Finite.mem_toFinset (Zeta23.zerosIn_finite a b)).mp hz).1
    by_cases h : Zeta23.zeroMult z = 1
    · norm_num [h]
    · have hm' : (2 : ℝ) ≤ Zeta23.zeroMult z := by exact_mod_cast (show 2 ≤ Zeta23.zeroMult z by omega)
      simpa [h] using hm'
  rw [(Zeta23.RH_implies_all_on_line hRH a b).2, hd, hn, hs]
  simpa [Finset.sum_add_distrib, Finset.sum_boole, mul_comm] using hsum

private theorem simple_of_distinct_windows (hRH : RiemannHypothesis)
    {a b : ℝ → ℝ} {d s : ℝ} (hs : s ≤ 2 * d - 1)
    (hd : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (d - ε) * (Zeta23.Ncount (a T) (b T) : ℝ) ≤ Zeta23.N0star (a T) (b T)) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (s - ε) * (Zeta23.Ncount (a T) (b T) : ℝ) ≤ Zeta23.Nsimple (a T) (b T) := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := hd (ε / 2) (by positivity)
  refine ⟨T₀, fun T hT => ?_⟩
  have hD := hT₀ T hT
  have hC := twice_distinct_le_total_add_simple hRH (a T) (b T)
  have hM := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (Zeta23.Ncount (a T) (b T)))
  linarith only [hD, hC, hM]

theorem simpleWindows7150082488 (hRH : RiemannHypothesis) :
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ((7150082488 / 10000000000 : ℝ) - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ Zeta23.Nsimple T (2 * T)) ∧
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ((7150082488 / 10000000000 : ℝ) - ε) * (Zeta23.Ncount 0 T : ℝ) ≤ Zeta23.Nsimple 0 T) := by
  obtain ⟨hD, hC⟩ := FrontierDistinctFinal5.distinctWindows5_10d hRH
  exact ⟨simple_of_distinct_windows hRH (a := fun T => T) (b := fun T => 2 * T)
      (hd := hD) (by norm_num),
    simple_of_distinct_windows hRH (a := fun _ => 0) (b := fun T => T)
      (hd := hC) (by norm_num)⟩

end DevineSimpleFromDistinct
end

#print axioms DevineSimpleFromDistinct.simpleWindows7150082488
