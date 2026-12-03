/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Diagonal pairings of powers of a single real prime letter. -/
import LocalisedPublic

noncomputable section
open Filter MeasureTheory Distinct67
open scoped BigOperators
namespace JointMarginalMoments

private theorem product_restrict {r : ℕ} (f : ℝ → ℝ) (x : Fin r → ℝ) (s : Finset (Fin r)) :
    (∏ i, f (Kern.restrict x s i)) = ∏ i ∈ s, f (x i) := by
  classical
  unfold Kern.restrict
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s rfl, Finset.prod_map]
  rfl

private theorem single_one (f : ℝ → ℝ) (r : ℕ) (u : Fin r → ℝ) :
    (Kern.single 1 (fun t => f (t 0))).f r u =
      if r = 1 then ∏ i, f (u i) else 0 := by
  by_cases h : r = 1
  · subst r
    simp [Kern.single]
  · simp [Kern.single, h]

/-- The subset convolution in the public kernel algebra generates one copy
of the product for each ordering of the coordinates. -/
theorem power_components (f : ℝ → ℝ) (n r : ℕ) (u : Fin r → ℝ) :
    ((Kern.single 1 (fun t => f (t 0))) ^ n).f r u =
      if r = n then (n.factorial : ℝ) * ∏ i, f (u i) else 0 := by
  classical
  induction n generalizing r with
  | zero =>
    by_cases h : r = 0
    · subst r; simp [Kern.one_f]
    · simp [Kern.one_f, h]
  | succ n ih =>
    rw [pow_succ', Kern.mul_f]
    have one (S : Finset (Fin r)) :
        (Kern.single 1 (fun t => f (t 0))).f S.card (Kern.restrict u S) *
          ((Kern.single 1 (fun t => f (t 0))) ^ n).f Sᶜ.card (Kern.restrict u Sᶜ) =
          if S.card = 1 ∧ r = n+1 then (n.factorial : ℝ) * ∏ i, f (u i) else 0 := by
      rw [single_one, ih]
      have hc := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at hc
      by_cases h : S.card = 1
      · by_cases he : r = n+1
        · have hc' : Sᶜ.card = n := by omega
          simp only [h, hc', he, ite_true, and_self]
          rw [product_restrict, product_restrict, ← mul_assoc, mul_comm _ (n.factorial : ℝ), mul_assoc,
            Finset.prod_mul_prod_compl]
        · have hc' : Sᶜ.card ≠ n := by omega
          simp [h, he, hc']
      · simp [h]
    simp_rw [one]
    by_cases h : r = n+1
    · subst r
      have hset : (Finset.univ.filter (fun s : Finset (Fin (n+1)) => s.card = 1)) =
          (Finset.univ : Finset (Fin (n+1))).powersetCard 1 := by ext S; simp
      simp only [and_true, ite_true, ← Finset.sum_filter, hset, Finset.sum_const,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right,
        nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
      ring
    · simp [h]

theorem dilated_power (ψ : ℝ) (f : ℝ → ℝ) (d : ℕ) :
    Kern.dilate ψ ((Kern.single 1 (fun t => f (t 0))) ^ d) =
      Kern.single d (fun u => (d.factorial : ℝ) * ∏ i, (ψ⁻¹ * f (u i / ψ))) := by
  ext r u
  change ψ⁻¹ ^ r * ((Kern.single 1 (fun t => f (t 0))) ^ d).f r (fun i => u i / ψ) = _
  rw [power_components]
  by_cases h : r = d
  · subst r
    rw [WPB.WK.single_f_self]
    simp only [ite_true, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · simp [Kern.single, h]

private theorem orthant_tensor (d : ℕ) (g : ℝ → ℝ) :
    (∫ u in Set.Ici (0 : Fin d → ℝ), ∏ i, g (u i)) =
      (∫ t in Set.Ici (0 : ℝ), g t) ^ d := by
  have hset : Set.Ici (0 : Fin d → ℝ) = Set.univ.pi (fun _ : Fin d => Set.Ici (0 : ℝ)) := by
    ext x
    simp [Set.mem_Ici, Pi.le_def]
  rw [hset]
  change (∫ u, ∏ i, g (u i) ∂(Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).restrict _) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_pow, Fintype.card_fin]

/-- The diagonal of a repeated real letter has factorial radial moments. -/
theorem diagonal_power (ψ : ℝ) (f : ℝ → ℝ) (d : ℕ) :
    let A := Kern.dilate ψ ((Kern.single 1 (fun t => f (t 0))) ^ d)
    pairing A A = (d.factorial : ℝ) * (∫ t in Set.Ici (0 : ℝ),
      t * (ψ⁻¹ * f (t / ψ)) ^ 2) ^ d := by
  dsimp only
  rw [dilated_power, WPD.XuAux.pairing_single]
  let g := fun t : ℝ => ψ⁻¹ * f (t / ψ)
  have point (u : Fin d → ℝ) :
      (∏ i, u i) * (((d.factorial : ℝ) * ∏ i, g (u i)) * ((d.factorial : ℝ) * ∏ i, g (u i))) =
      (d.factorial : ℝ)^2 * ∏ i, (u i * g (u i)^2) := by
    simp only [Finset.prod_mul_distrib, pow_two]
    ring
  change (d.factorial : ℝ)⁻¹ * (∫ u in Set.Ici (0 : Fin d → ℝ), (∏ i, u i) *
    (((d.factorial : ℝ) * ∏ i, g (u i)) * ((d.factorial : ℝ) * ∏ i, g (u i)))) =
    (d.factorial : ℝ) * (∫ t in Set.Ici (0 : ℝ), t * g t ^ 2) ^ d
  simp_rw [point]
  rw [integral_const_mul, orthant_tensor d (fun t => t * g t^2)]
  have h : (d.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  field_simp

/-- The marked-zero pairing between unequal homogeneous degrees can have
only adjacent-degree support in addition to the diagonal. -/
theorem separated_pairing {p q : ℕ} (F : (Fin p → ℝ) → ℝ) (G : (Fin q → ℝ) → ℝ)
    (hne : p ≠ q) (hleft : p + 1 ≠ q) (hright : q + 1 ≠ p) :
    pairing (Kern.single p F) (Kern.single q G) = 0 := by
  have off (r : ℕ) : pairTerm (Kern.single p F) (Kern.single q G) r = 0 := by
    have ht (u : Fin r → ℝ) : pairT1 (Kern.single p F) (Kern.single q G) r u = 0 := by
      by_cases hp : r = p
      · have hq : r ≠ q := by omega
        simp [pairT1, WPB.WK.single_f_ne G hq]
      · simp [pairT1, WPB.WK.single_f_ne F hp]
    have hs (u : Fin (r+1) → ℝ) : pairT2 (Kern.single p F) (Kern.single q G) r u = 0 := by
      unfold pairT2
      have lr : (Kern.single p F).f (r+1) u * (Kern.single q G).f r (Fin.init u) = 0 := by
        by_cases h : r = q
        · have h' : r+1 ≠ p := by omega
          simp [WPB.WK.single_f_ne F h']
        · simp [WPB.WK.single_f_ne G h]
      have rl : (Kern.single p F).f r (Fin.init u) * (Kern.single q G).f (r+1) u = 0 := by
        by_cases h : r = p
        · have h' : r+1 ≠ q := by omega
          simp [WPB.WK.single_f_ne G h']
        · simp [WPB.WK.single_f_ne F h]
      rw [lr, rl]; simp
    simp [pairTerm, ht, hs]
  simp [pairing, off]

#print axioms power_components
#print axioms diagonal_power
end JointMarginalMoments
end
