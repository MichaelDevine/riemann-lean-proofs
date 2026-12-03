/- Michael Devine <mike@circumjovial.com> · https://circumjovial.com
   Finite-height reflected moment for internally marked coefficients.
   Adapted from MMAux.inner_eq and MMAux.MM_eq of Kristian Muri Knausgård's
   knausgard-rh-localised-simple-71338 at josusanmartin/riemann 5925c715.
   Retains the factorization and factorials of the Apache-2.0 source. -/
import PublicLayer045
import MixedPrimeWeights

noncomputable section
open MeasureTheory Filter Topology Distinct67 Distinct67.WPD Distinct67.WPB.MB Distinct67.WPD.MMAux
open scoped BigOperators
namespace FortyBoxMarked.Mixed

def markedCoeff (l : Label) (P : Polynomial ℝ) (θ T : ℝ) (k : ℕ) : ℝ :=
  molCoef P θ T k * l.weight (Real.log T) k

def weightedHr (l : Label) (P : Polynomial ℝ) (θ : ℝ) {d r : ℕ} (u : Fin d → ℝ) (v : Fin r → ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ)^S.card *
    (Pc P θ (∑ i ∈ S, u i + ∑ j, v j) * psi r S u (∑ j, v j) * markAt l S u v)

def weightedGr (l : Label) (P : Polynomial ℝ) (θ : ℝ) {d : ℕ} (K : (Fin d → ℝ) → ℝ)
    (r : ℕ) (x : Fin (d+r) → ℝ) : ℝ :=
  K (fun i => x (Fin.castAdd r i)) * (∏ j : Fin r, ind (x (Fin.natAdd d j))) *
    weightedHr l P θ (fun i => x (Fin.castAdd r i)) (fun j => x (Fin.natAdd d j))

theorem weightedGr_append (l : Label) {P : Polynomial ℝ} {θ : ℝ} {d : ℕ} (K : (Fin d → ℝ) → ℝ)
    {r : ℕ} {T : ℝ} (hT : 1 < T) (p : Fin d → ℕ) {q : Fin r → ℕ} (hqr : ∀ j, (q j).Prime) :
    weightedGr l P θ K r (fun i => un T (Fin.append p q i)) =
      K (fun i => un T (p i)) * weightedHr l P θ (fun i => un T (p i)) (fun j => un T (q j)) := by
  simp only [weightedGr, Fin.append_left, Fin.append_right]
  rw [Finset.prod_eq_one (fun j _ => by rw [ind, if_pos (un_nonneg hT (hqr j).one_lt.le)]), mul_one]

theorem markedTermEval (l : Label) {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hKs : FnSymm K) {T : ℝ} (hT : 1 < T) {r : ℕ} (hr : r < 3)
    {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    {q : Fin r → ℕ} (hq : Function.Injective q) (hqr : ∀ j, (q j).Prime) (hpq : ∀ i j, p i ≠ q j)
    (S : Finset (Fin d)) :
    kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) *
      ((Real.log T)⁻¹ ^ 2 * (markedCoeff l P θ T ((∏ i ∈ S, p i) * ∏ j, q j) *
        ckn T ((∏ i ∈ S, p i) * ∏ j, q j) (∏ i, p i))) =
    (Real.log T)⁻¹ ^ (d + r) * ((∏ i, lam (p i)) * ∏ j, c2 (q j)) *
      (K (fun i => un T (p i)) * ((-1 : ℝ)^S.card *
        (Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j)) *
         psi r S (fun i => un T (p i)) (∑ j, un T (q j)) *
         markAt l S (fun i => un T (p i)) (fun j => un T (q j))))) := by
  let k := (∏ i ∈ S, p i) * ∏ j, q j
  have h := congrArg (fun z : ℝ => z * l.weight (Real.log T) k)
    (term_eval hP hθ hKs hT hr hp hpr hq hqr hpq S)
  rw [physical_mark l S p q hp hq hpr hqr hpq] at h
  unfold markedCoeff
  rw [physical_mark l S p q hp hq hpr hqr hpq]
  simp only [xp, un] at h ⊢
  linear_combination h

theorem markedInner (l : Label) {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hKs : FnSymm K) {R : ℝ} (hθR : θ ≤ R) {T : ℝ} (hT : 1 < T)
    {p : Fin d → ℕ} (hpd : p ∈ distinctPrimeTuples d (T ^ R)) :
    kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) *
      ∑ k ∈ Finset.Icc 1 ⌊T ^ R⌋₊, (Real.log T)⁻¹ ^ 2 * (markedCoeff l P θ T k * ckn T k (∏ i, p i)) =
    ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
      ∑ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
        (Real.log T)⁻¹ ^ (d + r) * ((∏ i, (lam (Fin.append p q i) + dl d i (Fin.append p q i))) *
          weightedGr l P θ K r (fun i => un T (Fin.append p q i))) := by
  classical
  have hp : Function.Injective p := (mem_dpt.mp hpd).2
  have hpr : ∀ i, (p i).Prime := fun i => ((mem_dpt.mp hpd).1 i).2
  set N := ⌊T ^ R⌋₊ with hN
  set f : ℕ → ℝ := fun k => (Real.log T)⁻¹ ^ 2 * (markedCoeff l P θ T k * ckn T k (∏ i, p i)) with hfdef
  have hfmol : ∀ k, f k ≠ 0 → molCoef P θ T k ≠ 0 := fun k hk h => hk (by simp [hfdef, markedCoeff, h])
  have hf : ∀ k, f k ≠ 0 → 1 ≤ k ∧ k ≤ N ∧ Squarefree k := fun k hk => molCoef_supp hT hθR (hfmol k hk)
  have hfS : ∀ S : Finset (Fin d), ∀ k', Nat.Coprime k' (∏ i, p i) → f ((∏ i ∈ S, p i) * k') ≠ 0 →
      k' ≤ N ∧ Squarefree k' ∧ k'.primeFactors.card < 3 := by
    intro S k' hk' hne
    obtain ⟨h1, h2, h3⟩ := hf _ hne
    have hg : 0 < ∏ i ∈ S, p i := Finset.prod_pos fun i _ => (hpr i).pos
    have hc : ckn T ((∏ i ∈ S, p i) * k') (∏ i, p i) ≠ 0 := fun h => hne (by simp [hfdef, markedCoeff, h])
    rw [← Finset.prod_mul_prod_compl S p,
      ckn_mul T hg (hk'.coprime_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ Sᶜ)))]
      at hc
    exact ⟨(Nat.le_mul_of_pos_left k' hg).trans h2, h3.squarefree_of_dvd (Dvd.intro_left _ rfl),
      (cexp_support hc).2⟩
  have key : ∀ r ∈ Finset.range 3, ∀ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
      ∑ S : Finset (Fin d), kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) * f ((∏ i ∈ S, p i) * ∏ j, q j) =
        (Real.log T)⁻¹ ^ (d + r) * ((∏ i, (lam (Fin.append p q i) + dl d i (Fin.append p q i))) *
          weightedGr l P θ K r (fun i => un T (Fin.append p q i))) := by
    intro r hr q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    have hqi : Function.Injective q := (mem_dpt.mp hq1).2
    have hqr : ∀ j, (q j).Prime := fun j => ((mem_dpt.mp hq1).1 j).2
    have hr3 : r < 3 := Finset.mem_range.mp hr
    simp only [hfdef]
    rw [Finset.sum_congr rfl fun S _ => markedTermEval l hP hθ hKs hT hr3 hp hpr hqi hqr hq2 S,
      ← Finset.mul_sum, weightedGr_append l K hT p hqr, weight_append p hqr]
    simp only [← Finset.mul_sum, weightedHr]
    ring
  calc kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 N, f k
      = kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) * ∑ S : Finset (Fin d),
          ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
            ∑ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
              f ((∏ i ∈ S, p i) * ∏ j, q j) := by
        rw [sum_gcd_split p hp hpr N f hf]
        congr 1
        exact Finset.sum_congr rfl fun S _ =>
          sum_coprime_split hpr N (T ^ R) le_rfl (fun k' => f ((∏ i ∈ S, p i) * k')) (hfS S)
    _ = ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
          ∑ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
            ∑ S : Finset (Fin d), kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) *
              f ((∏ i ∈ S, p i) * ∏ j, q j) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun S _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun r hr => ?_
        congr 1
        exact Finset.sum_congr rfl fun q hq => key r hr q hq

theorem markedMM (l : Label) {P : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hKs : FnSymm K) {R₀ R : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, u i ≤ R₀)
    (hθR : θ ≤ R) (hdR : (d : ℝ) * R₀ ≤ R) {T : ℝ} (hT : 1 < T) :
    MM T (markedCoeff l P θ T) (kernCoef d K T) =
      (d.factorial : ℝ)⁻¹ * ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
        ((Real.log T)⁻¹ ^ (d + r) * ∑ w ∈ distinctPrimeTuples (d + r) (T ^ R),
          (∏ i, (lam (w i) + dl d i (w i))) * weightedGr l P θ K r (fun i => un T (w i))) := by
  classical
  set N := ⌊T ^ R⌋₊ with hN
  set x := markedCoeff l P θ T
  set a := kernCoef d K T
  have hxs : ∀ k, x k ≠ 0 → k ∈ Finset.Icc 1 N := fun k hk => by
    obtain ⟨h1, h2, -⟩ := molCoef_supp hT hθR (left_ne_zero_of_mul (show molCoef P θ T k * l.weight (Real.log T) k ≠ 0 from hk))
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have has : ∀ n, a n ≠ 0 → (1 ≤ n ∧ n ≤ N) ∧ Squarefree n ∧ n.primeFactors.card = d :=
    fun n hn => kernCoef_supp hR₀ hdR hT hn

  have h1 : MM T x a = ∑ n ∈ Finset.Icc 1 N, a n / n *
      ∑ k ∈ Finset.Icc 1 N, (Real.log T)⁻¹ ^ 2 * (x k * ckn T k n) := by
    have hin : ∀ k, ∑' n : ℕ, x k * a n / n * ckn T k n =
        ∑ n ∈ Finset.Icc 1 N, x k * a n / n * ckn T k n := by
      intro k
      refine tsum_eq_sum fun n hn => ?_
      have : a n = 0 := by
        by_contra h
        exact hn (Finset.mem_Icc.mpr (has n h).1)
      simp [this]
    have hout : ∑' k : ℕ, ∑ n ∈ Finset.Icc 1 N, x k * a n / n * ckn T k n =
        ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, x k * a n / n * ckn T k n := by
      refine tsum_eq_sum fun k hk => ?_
      have : x k = 0 := by
        by_contra h
        exact hk (hxs k h)
      simp [this]
    rw [MM]
    simp_rw [hin]
    rw [hout]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring

  set Φ : ℕ → ℝ := fun n => a n / n * ∑ k ∈ Finset.Icc 1 N, (Real.log T)⁻¹ ^ 2 * (x k * ckn T k n) with hΦ
  have hΦa : ∀ n, Φ n ≠ 0 → a n ≠ 0 := fun n hn h => hn (by simp [hΦ, h])
  have h2 : ∑ n ∈ Finset.Icc 1 N, Φ n =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Squarefree n ∧ n.primeFactors.card = d), Φ n :=
    (Finset.sum_filter_of_ne fun n _ hn => (has n (hΦa n hn)).2).symm
  have h3 := sum_dpt_prod d N (T ^ R) le_rfl Φ (fun p _ hne => (has _ (hΦa _ hne)).1.2)
  have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
  have h4 : MM T x a = (d.factorial : ℝ)⁻¹ * ∑ p ∈ distinctPrimeTuples d (T ^ R), Φ (∏ i, p i) := by
    rw [h1, h3, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
    exact h2
  rw [h4]
  congr 1
  rw [Finset.sum_congr rfl fun p hp => markedInner l hP hθ hKs hθR hT hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_dpt_append d r (T ^ R)]
  simp only [Finset.mul_sum]

#print axioms markedMM
end FortyBoxMarked.Mixed
end
