-- Michael Devine | mike@circumjovial.com | https://circumjovial.com
import XuSimpleZeros

open scoped BigOperators
open Zeta23

private theorem xu_count_simple (hRH : RiemannHypothesis) (T : ℝ) :
    2 * (Zeta23.N0star 0 T : ℝ) ≤ (Zeta23.Ncount 0 T : ℝ) + (Zeta23.Nsimple 0 T : ℝ) := by
  classical
  let F := (Zeta23.zerosIn_finite 0 T).toFinset
  have hd : Zeta23.Ndist 0 T = F.card := by
    unfold Zeta23.Ndist
    have hf : (F : Set ℂ) = Zeta23.zerosIn 0 T := Set.Finite.coe_toFinset _
    rw [← hf, Set.ncard_coe_finset]
  have hs : Zeta23.Nsimple 0 T = (F.filter (fun z => Zeta23.zeroMult z = 1)).card := by
    unfold Zeta23.Nsimple
    rw [← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [F]
  have hn : (Zeta23.Ncount 0 T : ℝ) = ∑ z ∈ F, (Zeta23.zeroMult z : ℝ) := by
    unfold Zeta23.Ncount
    rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite 0 T), Nat.cast_sum]
  have hsum : (∑ _z ∈ F, (2 : ℝ)) ≤
      ∑ z ∈ F, ((Zeta23.zeroMult z : ℝ) + if Zeta23.zeroMult z = 1 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro z hz
    have hm : 1 ≤ Zeta23.zeroMult z :=
      Zeta23.zetaSeam.one_le_mult z ((Set.Finite.mem_toFinset (Zeta23.zerosIn_finite 0 T)).mp hz).1
    by_cases h : Zeta23.zeroMult z = 1
    · norm_num [h]
    · have hm' : (2 : ℝ) ≤ Zeta23.zeroMult z := by exact_mod_cast (show 2 ≤ Zeta23.zeroMult z by omega)
      simpa [h] using hm'
  rw [(Zeta23.RH_implies_all_on_line hRH 0 T).2, hd, hn, hs]
  simpa [Finset.sum_add_distrib, Finset.sum_boole, mul_comm] using hsum

/-- Michael Devine's simple-zero corollary of the eight-detector distinct-zero theorem, under RH. -/
theorem devine_simple_zeros_fullscale (hRH : RiemannHypothesis) :
    ∀ ε > (0 : ℝ), ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ((7127988084695677740374459624784369347858974492211694521760654840900887 : ℝ) / 10000000000000000000000000000000000000000000000000000000000000000000000 - ε) * (Zeta23.Ncount 0 T : ℝ)
        ≤ Zeta23.Nsimple 0 T := by
  intro ε hε
  obtain ⟨T₀, h⟩ := (DevineXuJoint.distinct_856399404234_of_RH hRH).2 (ε/2) (by positivity)
  refine ⟨T₀, fun T hT => ?_⟩
  have hD := h T hT
  have hS := xu_count_simple hRH T
  have hN := Nat.cast_nonneg (α := ℝ) (Zeta23.Ncount 0 T)
  linarith
#print axioms devine_simple_zeros_fullscale
