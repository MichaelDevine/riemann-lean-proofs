/- Michael Devine <mike@circumjovial.com> · https://circumjovial.com
   Distinct-zero windows from one smoothed signed-multiplicity premise, on the shared public stack.
   Adapted from the retained-transfer glue of Michael Devine's accepted entry (RetunedFinal: costAt,
   sharp_cost, distinct_from_simple) and from the sharp-window step of SimpleWindows. Apache-2.0.

   The premise `SmoothCostUpper lam c` says that the smoothed average of
     cost lam m = 1 - 1/m + lam * [m = 1]
   is at most c. With lam = 0 it has the shape of the public `Distinct67.DistinctBound (1 - c)`; with
   lam = 49858211/149716422 and c = 1 - intercept it is the retained eight-detector statement. Any certificate
   for it, together with a dyadic simple-zero floor b, gives distinct floors 1 - c + lam*b in both windows.
   Authoring model: Claude Opus 5.5 (C1). -/
import SharedSimpleWindows

noncomputable section
open Filter
open scoped BigOperators
namespace MarkedDistinctWindows

/-- Inverse-multiplicity defect plus `lam` times the simple-zero indicator. -/
def cost (lam : ℝ) (m : ℕ) : ℝ := 1 - 1 / (m : ℝ) + lam * (if m = 1 then 1 else 0)

theorem cost_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (m : ℕ) : 0 ≤ cost lam m := by
  by_cases h : m = 0
  · simp [cost, h]
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hm
  simp only [div_one] at hinv
  unfold cost
  split_ifs <;> nlinarith

/-- The single analytic premise for the distinct track. -/
def SmoothCostUpper (lam c : ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∃ w : TMA.HeightWeight, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
    HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
      TMA.cw w.h T z * cost lam (Zeta23.zeroMult z)) v ∧ v ≤ (c + η) * TMA.Dsc T

/-- Sharp window sum of the cost: zeros with multiplicity minus distinct zeros plus `lam` simple zeros. -/
theorem sharp_cost (hRH : RiemannHypothesis) (lam T : ℝ) :
    FejerBands.sharp T (fun z => cost lam (Zeta23.zeroMult z)) =
      (Zeta23.Ncount T (2*T) : ℝ) - (Zeta23.N0star T (2*T) : ℝ) +
        lam * (Zeta23.Nsimple T (2*T) : ℝ) := by
  classical
  let F := ThirdMoment.zerosFinset T (2*T)
  have hs : Zeta23.Nsimple T (2*T) = (F.filter (fun z => Zeta23.zeroMult z = 1)).card := by
    unfold Zeta23.Nsimple
    rw [← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [F, ThirdMoment.zerosFinset]
  have hd : (Zeta23.N0star T (2*T) : ℝ) = F.card := by
    rw [(Zeta23.RH_implies_all_on_line hRH T (2*T)).2, ThirdMoment.Ndist_eq]
  change (∑ z ∈ F, (Zeta23.zeroMult z : ℝ) * cost lam (Zeta23.zeroMult z)) = _
  have hpt : ∀ z ∈ F, (Zeta23.zeroMult z : ℝ) * cost lam (Zeta23.zeroMult z) =
      (Zeta23.zeroMult z : ℝ) - 1 + lam * (if Zeta23.zeroMult z = 1 then 1 else 0) := by
    intro z hz
    by_cases hm : Zeta23.zeroMult z = 1
    · simp [cost, hm]
    · have hmpos : (0 : ℝ) < Zeta23.zeroMult z := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (ThirdMoment.one_le_mult_of_mem hz))
      simp [cost, hm, mul_sub, hmpos.ne']
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hs, hd, ThirdMoment.Ncount_eq]
  simp [F, Finset.sum_boole]

/-- Dyadic window: a smoothed cost bound and a dyadic simple floor give the dyadic distinct floor. -/
theorem dyadic (hRH : RiemannHypothesis) {lam c b : ℝ} (hlam : 0 ≤ lam) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hcost : SmoothCostUpper lam c)
    (hs : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (b - ε) * (Zeta23.Ncount T (2*T) : ℝ) ≤ (Zeta23.Nsimple T (2*T) : ℝ)) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (1 - c + lam*b - ε) * (Zeta23.Ncount T (2*T) : ℝ) ≤ (Zeta23.N0star T (2*T) : ℝ) := by
  intro ε hε
  let η : ℝ := min 1 (ε / (3 + lam))
  have h3 : 0 < 3 + lam := by linarith
  have hη : 0 < η := lt_min one_pos (div_pos hε h3)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η * (3 + lam) ≤ ε := by
    have := min_le_right (1 : ℝ) (ε / (3 + lam))
    calc η * (3 + lam) ≤ ε / (3 + lam) * (3 + lam) := mul_le_mul_of_nonneg_right this h3.le
      _ = ε := div_mul_cancel₀ ε h3.ne'
  have hcoeff : 0 ≤ c + η := by linarith
  have hmul : (c + η) * (1 + η) + lam * η ≤ c + ε := by
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη1), mul_nonneg hc0 hη.le,
      mul_nonneg (sub_nonneg.mpr hc1) hη.le]
  obtain ⟨w, hw⟩ := hcost η hη
  obtain ⟨T₀, hT₀⟩ := BHB.Final.Dsc_le_Ncount hη
  obtain ⟨T₁, hT₁⟩ := hs η hη
  apply eventually_atTop.mp
  filter_upwards [hw, eventually_ge_atTop T₀, eventually_ge_atTop T₁, eventually_gt_atTop (0:ℝ)]
    with T ⟨v, hv, hv'⟩ hT hT' ht
  have hsharp := PrimeVariance.sharp_majorized w ht (fun z => cost lam (Zeta23.zeroMult z))
    (fun z => cost lam (Zeta23.zeroMult z)) (fun z => cost_nonneg hlam _) (fun _ => le_rfl) hv
  rw [sharp_cost hRH lam T] at hsharp
  have hscale := mul_le_mul_of_nonneg_left (hT₀ T hT) hcoeff
  have hsimple := mul_le_mul_of_nonneg_left (hT₁ T hT') hlam
  have hn : (0 : ℝ) ≤ (Zeta23.Ncount T (2*T) : ℝ) := Nat.cast_nonneg _
  have hfinal := mul_le_mul_of_nonneg_right hmul hn
  nlinarith [hsharp, hv', hscale, hsimple, hfinal]

/-- Both sharp windows for the distinct count, from the single smooth premise and a dyadic simple floor. -/
theorem both_windows (hRH : RiemannHypothesis) {lam c b : ℝ} (hlam : 0 ≤ lam) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hcost : SmoothCostUpper lam c)
    (hs : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (b - ε) * (Zeta23.Ncount T (2*T) : ℝ) ≤ (Zeta23.Nsimple T (2*T) : ℝ)) :
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (1 - c + lam*b - ε) * (Zeta23.Ncount T (2*T) : ℝ) ≤ (Zeta23.N0star T (2*T) : ℝ)) ∧
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (1 - c + lam*b - ε) * (Zeta23.Ncount 0 T : ℝ) ≤ (Zeta23.N0star 0 T : ℝ)) := by
  have hd := dyadic hRH hlam hc0 hc1 hcost hs
  exact ⟨hd, Zeta23.cumulative_of_dyadic Zeta23.zetaSeam Zeta23.riemannVonMangoldt_zeta
    (fun _ _ _ => Zeta23.N0star_add' Zeta23.zetaSeam) hd⟩

/-- Monotone form for a board fraction `d` below the affine image. -/
theorem both_windows_le (hRH : RiemannHypothesis) {lam c b d : ℝ} (hlam : 0 ≤ lam) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hcost : SmoothCostUpper lam c)
    (hs : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (b - ε) * (Zeta23.Ncount T (2*T) : ℝ) ≤ (Zeta23.Nsimple T (2*T) : ℝ))
    (hd : d ≤ 1 - c + lam*b) :
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (d - ε) * (Zeta23.Ncount T (2*T) : ℝ) ≤ (Zeta23.N0star T (2*T) : ℝ)) ∧
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (d - ε) * (Zeta23.Ncount 0 T : ℝ) ≤ (Zeta23.N0star 0 T : ℝ)) := by
  obtain ⟨h₁, h₂⟩ := both_windows hRH hlam hc0 hc1 hcost hs
  constructor
  · intro ε hε
    obtain ⟨T₀, hT₀⟩ := h₁ ε hε
    exact ⟨T₀, fun T hT => (mul_le_mul_of_nonneg_right (sub_le_sub_right hd ε)
      (Nat.cast_nonneg (α := ℝ) _)).trans (hT₀ T hT)⟩
  · intro ε hε
    obtain ⟨T₀, hT₀⟩ := h₂ ε hε
    exact ⟨T₀, fun T hT => (mul_le_mul_of_nonneg_right (sub_le_sub_right hd ε)
      (Nat.cast_nonneg (α := ℝ) _)).trans (hT₀ T hT)⟩

#print axioms both_windows_le
end MarkedDistinctWindows
end
