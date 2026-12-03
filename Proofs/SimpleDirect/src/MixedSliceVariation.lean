/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Coordinate bounded variation suffices for the localized mixed trace.
   Prime-factor assembly is adapted from Kristian Knausgård's Apache-2.0
   Distinct67.WPD.XuAux.condN_of in his localized proof (PublicLayer046).
   The variation step here handles discontinuous bin functions. -/
import MixedMarkedWord

noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators
namespace Distinct67.WPD.XuAux

theorem condN_of_sliceVariation {e : ℕ} {F : (Fin (e + 1) → ℝ) → ℝ} (hF : FnRegular F) (hFs : FnSymm F) {h : ℝ} (hh : h < 1)
    (hFh : ∀ u, F u ≠ 0 → ∑ i, u i ≤ h) {B L : ℝ} (hB : ∀ u, |F u| ≤ B) (hL : 0 ≤ L)
    (hvar : ∀ v : Fin e → ℝ, eVariationOn (fun t => F (Fin.cons t v)) (Set.Ici 0) ≤ ENNReal.ofReal L)
    {T : ℝ} (hT : 1 < T) : CondN h (e + 1) (B + L) T (kernCoef (e + 1) F T) where
  supp n hn := by
    obtain ⟨h1, h2, h3⟩ := kernCoef_supp hFh hT hn
    exact ⟨h1, h2, h3.le⟩
  bdd n := by
    have hP := prod_un_nonneg hT n
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    by_cases hs : Squarefree n ∧ n.primeFactors.card = e + 1
    · rw [kernCoef_of F T hs.1 hs.2, abs_mul, abs_of_nonneg hP, mul_comm (B + L)]
      exact mul_le_mul_of_nonneg_left ((hB _).trans (by linarith)) hP
    · rw [kernCoef_of_not F T hs, abs_zero]
      exact mul_nonneg (by linarith) hP
  bv m hm := by
    classical
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    obtain ⟨R, hR⟩ := hF.supp

    by_cases hs : Squarefree m ∧ m.primeFactors.card = e
    · obtain ⟨hsq, hc⟩ := hs
      set q : Fin e → ℕ := fun i => m.primeFactors.orderEmbOfFin hc i with hq
      set v : Fin e → ℝ := fun i => un T (q i) with hv
      set c : ℝ := ∏ i, un T (q i) with hcdef
      have hq_mem : ∀ i, q i ∈ m.primeFactors := fun i => Finset.orderEmbOfFin_mem _ _ _
      have hq_prime : ∀ i, (q i).Prime := fun i => Nat.prime_of_mem_primeFactors (hq_mem i)
      have hq_inj : Function.Injective q := (m.primeFactors.orderEmbOfFin hc).injective
      have hq_prod : ∏ i, q i = m := by
        rw [hq, prod_orderEmb_nat hc]
        exact Nat.prod_primeFactors_of_squarefree hsq
      have hv0 : ∀ i, 0 ≤ v i := fun i => un_nonneg' hT _
      have hc0 : 0 ≤ c := Finset.prod_nonneg fun i _ => hv0 i

      have hval : ∀ p, p.Prime → ¬ p ∣ m →
          kernCoef (e + 1) F T (p * m) = un T p * (c * F (Fin.cons (un T p) v)) := by
        intro p hp hpm
        set x : Fin (e + 1) → ℕ := Fin.cons p q with hx
        have hx_inj : Function.Injective x := by
          refine Fin.cons_injective_iff.mpr ⟨?_, hq_inj⟩
          rintro ⟨i, hi⟩
          apply hpm
          rw [← hi]
          exact Nat.dvd_of_mem_primeFactors (hq_mem i)
        have hx_prime : ∀ i, (x i).Prime := fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [x] using hp
          · simpa [x] using hq_prime j
        have hprod : ∏ i, x i = p * m := by
          rw [hx, Fin.prod_cons, hq_prod]
        have hux : (fun i => un T (x i)) = Fin.cons (un T p) v := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [x]
          · simp [x, v]
        rw [← hprod, kernCoef_tuple hFs T x hx_inj hx_prime, hux, Fin.prod_cons]
        ring

      by_cases hn : ∀ t, 0 ≤ t → F (Fin.cons t v) = 0
      · refine ⟨fun _ => 0, fun t _ => by simp only [abs_zero]; linarith, ?_, ?_⟩
        · rw [eVariationOn.constant_on (by simp [Set.Subsingleton])]; exact zero_le
        · intro p hp hpm
          rw [hval p hp hpm,hn _ (un_nonneg' hT p),mul_zero,mul_zero]
      · push Not at hn
        obtain ⟨t,ht,hne⟩ := hn
        have hsum := hFh _ hne
        rw [Fin.sum_cons] at hsum
        have hc1 : c ≤ 1 := by
          refine Finset.prod_le_one₀ (fun i _ => hv0 i) fun i _ => ?_
          have hu := Finset.single_le_sum (fun j _ => hv0 j) (Finset.mem_univ i)
          show v i ≤ 1
          linarith
        refine ⟨fun t => c*F (Fin.cons t v), ?_, ?_, fun p hp hpm => hval p hp hpm⟩
        · intro t _
          rw [abs_mul,abs_of_nonneg hc0]
          exact (mul_le_mul hc1 (hB _) (abs_nonneg _) zero_le_one).trans (by linarith)
        · have lip : LipschitzWith 1 (fun z : ℝ => c*z) := by
            apply LipschitzWith.of_dist_le_mul
            intro x y
            simp only [NNReal.coe_one,one_mul,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg hc0]
            exact mul_le_of_le_one_left (abs_nonneg _) hc1
          have var := lip.lipschitzOnWith.comp_eVariationOn_le (s:=Set.Ici 0)
            (g:=fun t => F (Fin.cons t v)) (Set.mapsTo_univ _ _)
          simp only [ENNReal.coe_one,one_mul,Function.comp_def] at var
          exact var.trans ((hvar v).trans (ENNReal.ofReal_le_ofReal (by linarith)))
    · refine ⟨fun _ => 0, fun t _ => by simp only [abs_zero]; linarith, ?_, fun p hp hpm => ?_⟩
      · refine (eVariationOn_Ici_le (L := 0) (b := 0) le_rfl le_rfl (fun t s _ _ => by simp)
          (fun t _ => rfl)).trans ?_
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [mul_zero]
        by_contra hne
        obtain ⟨hsq, hc, _⟩ := kernCoef_ne_zero hne
        apply hs
        have hm0 : m ≠ 0 := by omega
        have hpf : (p * m).primeFactors = insert p m.primeFactors := by
          rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors, Finset.insert_eq]
        have hpn : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
        rw [hpf, Finset.card_insert_of_notMem hpn] at hc
        exact ⟨hsq.of_mul_right, by omega⟩


#print axioms condN_of_sliceVariation
end Distinct67.WPD.XuAux
end
