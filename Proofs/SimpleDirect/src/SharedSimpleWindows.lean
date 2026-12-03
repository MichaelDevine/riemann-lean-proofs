/- Michael Devine <mike@circumjovial.com> · https://circumjovial.com
   Derived from Knausgård's sharp window majorization and the Bui–Heath-Brown
   counting interface. Apache-2.0. This specialization uses the indicator
   for repeated zero indices instead of inverse multiplicity. -/
import PublicLayer031

noncomputable section
open Filter
open scoped BigOperators
namespace MarkedSimpleWindows

def repeatIndicator (z : ℂ) : ℝ := if Zeta23.zeroMult z = 1 then 0 else 1

theorem repeat_nonneg (z : ℂ) : 0 ≤ repeatIndicator z := by
  unfold repeatIndicator
  split <;> norm_num

theorem sharp_repeat (T : ℝ) :
    FejerBands.sharp T repeatIndicator =
      (Zeta23.Ncount T (2 * T) : ℝ) - Zeta23.Nsimple T (2 * T) := by
  unfold FejerBands.sharp
  rw [ThirdMoment.Ncount_eq, ThirdMoment.Nsimple_eq]
  have hid (z : ℂ) : (Zeta23.zeroMult z : ℝ) * repeatIndicator z =
      (Zeta23.zeroMult z : ℝ) - (if Zeta23.zeroMult z = 1 then (1:ℝ) else 0) := by
    by_cases h : Zeta23.zeroMult z = 1 <;> simp [repeatIndicator, h]
  simp_rw [hid]
  rw [Finset.sum_sub_distrib, Finset.sum_boole]

def SmoothRepeatUpper (s : ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∃ w : TMA.HeightWeight, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
    HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
      TMA.cw w.h T z * repeatIndicator z) v ∧ v ≤ (1 - s + η) * TMA.Dsc T

def WindowFloor (s : ℝ) (a b : ℝ → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (s - ε) * (Zeta23.Ncount (a T) (b T) : ℝ) ≤ Zeta23.Nsimple (a T) (b T)

theorem dyadic {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h : SmoothRepeatUpper s) :
    WindowFloor s id (fun T => 2*T) := by
  intro ε hε
  let η : ℝ := min 1 (ε/3)
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : 3*η ≤ ε := by linarith [show η ≤ ε/3 from min_le_right _ _]
  have hcoeff : 0 ≤ 1 - s + η := by linarith
  have hmul : (1 - s + η) * (1 + η) ≤ 1 - s + ε := by
    nlinarith [mul_nonneg hs0 hη.le, mul_nonneg (sub_nonneg.mpr hη1) hη.le]
  obtain ⟨w, hw⟩ := h η hη
  obtain ⟨T₀,hT₀⟩ := BHB.Final.Dsc_le_Ncount hη
  apply eventually_atTop.mp
  filter_upwards [hw, eventually_ge_atTop T₀, eventually_gt_atTop (0:ℝ)] with T ⟨v,hv,hv'⟩ hT ht
  have hsharp := PrimeVariance.sharp_majorized w ht repeatIndicator repeatIndicator
    repeat_nonneg (fun _ => le_rfl) hv
  rw [sharp_repeat] at hsharp
  have hscale := mul_le_mul_of_nonneg_left (hT₀ T hT) hcoeff
  have hfinal := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg (Zeta23.Ncount T (2*T)) : (0:ℝ) ≤ _)
  change (s-ε) * (Zeta23.Ncount T (2*T) : ℝ) ≤ Zeta23.Nsimple T (2*T)
  rw [← mul_assoc] at hscale
  linarith

private theorem simple_add {a b d : ℝ} (hab : a ≤ b) (hbd : b ≤ d) :
    Zeta23.Nsimple a d = Zeta23.Nsimple a b + Zeta23.Nsimple b d := by
  unfold Zeta23.Nsimple
  rw [Zeta23.zerosIn_union hab hbd, Set.union_inter_distrib_right]
  refine Set.ncard_union_eq ?_ ((Zeta23.zerosIn_finite a b).subset Set.inter_subset_left)
    ((Zeta23.zerosIn_finite b d).subset Set.inter_subset_left)
  rw [Set.disjoint_left]
  rintro z ⟨⟨_, _, hb⟩, _⟩ ⟨⟨_, ha, _⟩, _⟩
  exact absurd hb (not_le.2 ha)

theorem both_windows {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h : SmoothRepeatUpper s) :
    WindowFloor s id (fun T => 2*T) ∧ WindowFloor s (fun _ => 0) id := by
  have hd := dyadic hs0 hs1 h
  exact ⟨hd, Zeta23.cumulative_of_dyadic Zeta23.zetaSeam Zeta23.riemannVonMangoldt_zeta
    (fun _ _ _ => simple_add) hd⟩

#print axioms both_windows
end MarkedSimpleWindows
end
