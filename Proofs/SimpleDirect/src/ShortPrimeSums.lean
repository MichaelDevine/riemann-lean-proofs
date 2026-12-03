/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Prime sums with the weights `log q / (q - 1)` and a cut of the primes below `T^δ(T)`.
   The public Mertens theorem for distinct prime tuples (`mertens_all`) and its error lemma
   (`err_tendsto`) give the limit of `(log T)^{-e} ∑ ∏ c2(w_i) G(log w / log T)` over distinct
   prime tuples as the integral of `G` over the positive orthant. Restricting every prime to
   `q ≥ T^δ(T)` with `δ(T) → 0` does not change the limit: the removed part is bounded with the
   public Mertens upper bound (`sum_lam_le`). Stated for one prime (as a sum over primes) and for
   pairs. -/
import ShortSquarefree
noncomputable section
open MeasureTheory Filter Topology Distinct67 Distinct67.WPB.MB Distinct67.WPD.MMAux
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

theorem lam_add_eps {q : ℕ} (hq : q.Prime) : lam q + eps q = c2 q := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have h1 : (q:ℝ) - 1 ≠ 0 := by linarith
  have h0 : (q:ℝ) ≠ 0 := by linarith
  simp only [lam, eps, c2]
  field_simp
  ring

theorem c2_nonneg {q : ℕ} (hq : q.Prime) : 0 ≤ c2 q := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  unfold c2
  exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)

theorem c2_le_one {q : ℕ} (hq : q.Prime) : c2 q ≤ 1 := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  unfold c2
  rw [div_le_one (by linarith)]
  exact Real.log_le_sub_one_of_pos (by linarith)

/-- Mertens for distinct prime tuples with the weights `log q / (q - 1)`. -/
theorem c2_mertens (e : ℕ) (G : (Fin e → ℝ) → ℝ) (hG : FnRegular G) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ u, G u ≠ 0 → ∀ i, u i ≤ R) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ ^ e * ∑ w ∈ distinctPrimeTuples e (T ^ R),
      (∏ i, c2 (w i)) * G (fun i => un T (w i))) atTop
      (𝓝 (∫ u in Set.Ici (0 : Fin e → ℝ), G u)) := by
  have hM := mertens_all e G hG R hR
  obtain ⟨C, hC⟩ := hG.bdd
  have hE := err_tendsto e (fun _ q => eps q) (fun _ N => sum_eps_le N) G hC hR0
  have := hM.add hE
  rw [add_zero] at this
  refine this.congr fun T => ?_
  simp only [msum]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  have hpr : ∀ i, (w i).Prime := fun i => ((mem_dpt.mp hw).1 i).2
  rw [Finset.prod_congr rfl fun i _ => (lam_add_eps (hpr i)).symm]
  simp only [lam]
  ring

/-- Mertens upper bound with the weights `log q / (q - 1)`. -/
theorem sum_c2_le {T R : ℝ} (hT : 1 < T) (hR : 0 ≤ R) :
    ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, |c2 q| ≤
      R * Real.log T + (Real.log 4 + 4 + E0) := by
  calc ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, |c2 q|
      ≤ ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, (|lam q| + |eps q|) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [← lam_add_eps (Finset.mem_filter.mp hq).2]
        exact abs_add_le _ _
    _ = ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, |lam q| +
          ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, |eps q| := Finset.sum_add_distrib
    _ ≤ (R * Real.log T + (Real.log 4 + 4)) + E0 := add_le_add (sum_lam_le hT hR) (sum_eps_le _)
    _ = R * Real.log T + (Real.log 4 + 4 + E0) := by ring

/-- The same bound restricted to the primes below `T^δ`. -/
theorem sum_c2_small_le {T R δ : ℝ} (hT : 1 < T) :
    ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, |if (q:ℝ) < T ^ δ then c2 q else 0| ≤
      max δ 0 * Real.log T + (Real.log 4 + 4 + E0) := by
  have hT0 : (0:ℝ) < T := by linarith
  have h1 : ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, |if (q:ℝ) < T ^ δ then c2 q else 0| =
      ∑ q ∈ ((Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime).filter (fun q : ℕ => (q:ℝ) < T ^ δ), |c2 q| := by
    rw [Finset.sum_filter (fun q : ℕ => (q:ℝ) < T ^ δ) (fun q => |c2 q|)]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [h1]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => abs_nonneg _))
    (sum_c2_le hT (le_max_right δ 0))
  intro q hq
  obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
  obtain ⟨hq3, hq4⟩ := Finset.mem_filter.mp hq1
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq3).1, Nat.le_floor ?_⟩, hq4⟩
  exact hq2.le.trans (Real.rpow_le_rpow_of_exponent_le hT.le (le_max_left δ 0))

/-- A sum over the one-element distinct prime tuples is a sum over the primes. -/
theorem sum_dpt_one (Y : ℝ) (F : ℕ → ℝ) :
    ∑ w ∈ distinctPrimeTuples 1 Y, F (w 0) = ∑ q ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, F q := by
  refine Finset.sum_bij (fun w _ => w 0) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨h1, -⟩ := mem_dpt.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (h1 0).1, (h1 0).2⟩
  · intro w _ w' _ h
    funext i
    rw [Fin.eq_zero i]
    exact h
  · intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    refine ⟨fun _ => q, mem_dpt.mpr ⟨fun _ => ⟨Finset.mem_Icc.mp hq1, hq2⟩, ?_⟩, rfl⟩
    intro a b _
    rw [Fin.eq_zero a, Fin.eq_zero b]
  · intro w _
    rfl

/-- Mertens for one prime with the weight `log q / (q - 1)`, as a sum over the primes. -/
theorem prime_sum_tendsto (G : (Fin 1 → ℝ) → ℝ) (hG : FnRegular G) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ u, G u ≠ 0 → ∀ i, u i ≤ R) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ * ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
      c2 q * G (fun _ => un T q)) atTop (𝓝 (∫ u in Set.Ici (0 : Fin 1 → ℝ), G u)) := by
  refine (c2_mertens 1 G hG hR0 hR).congr fun T => ?_
  rw [pow_one, ← sum_dpt_one (T ^ R) (fun q => c2 q * G (fun _ => un T q))]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fin.prod_univ_one]
  congr 2
  funext i
  rw [Fin.eq_zero i]

/-- The same with the primes below `T^δ(T)` removed, `δ(T) → 0`. -/
theorem prime_sum_cut_tendsto (G : (Fin 1 → ℝ) → ℝ) (hG : FnRegular G) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ u, G u ≠ 0 → ∀ i, u i ≤ R) (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ * ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
      c2 q * ((if T ^ δ T ≤ (q:ℝ) then 1 else 0) * G (fun _ => un T q))) atTop
      (𝓝 (∫ u in Set.Ici (0 : Fin 1 → ℝ), G u)) := by
  obtain ⟨C, hC⟩ := hG.bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set c0 : ℝ := Real.log 4 + 4 + E0 with hc0
  -- the removed part tends to zero
  have hD : Tendsto (fun T : ℝ => (Real.log T)⁻¹ * ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
      (if (q:ℝ) < T ^ δ T then c2 q else 0) * G (fun _ => un T q)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have hmax : Tendsto (fun T : ℝ => max (δ T) 0) atTop (𝓝 0) := by
      simpa using hδ.max (tendsto_const_nhds (x := (0:ℝ)))
    have hlim : Tendsto (fun T : ℝ => C * (max (δ T) 0 + (Real.log T)⁻¹ * c0)) atTop (𝓝 0) := by
      simpa using (hmax.add (hinv.mul_const c0)).const_mul C
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have hL : 0 < Real.log T := Real.log_pos hT
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hL)]
    have h1 : |∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
        (if (q:ℝ) < T ^ δ T then c2 q else 0) * G (fun _ => un T q)| ≤
        C * (max (δ T) 0 * Real.log T + c0) := by
      calc |∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
            (if (q:ℝ) < T ^ δ T then c2 q else 0) * G (fun _ => un T q)|
          ≤ ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
              |if (q:ℝ) < T ^ δ T then c2 q else 0| * C := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
        _ = C * ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
              |if (q:ℝ) < T ^ δ T then c2 q else 0| := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => mul_comm _ _
        _ ≤ C * (max (δ T) 0 * Real.log T + c0) :=
            mul_le_mul_of_nonneg_left (sum_c2_small_le hT) hC0
    calc (Real.log T)⁻¹ * |∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
          (if (q:ℝ) < T ^ δ T then c2 q else 0) * G (fun _ => un T q)|
        ≤ (Real.log T)⁻¹ * (C * (max (δ T) 0 * Real.log T + c0)) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hL).le
      _ = C * (max (δ T) 0 + (Real.log T)⁻¹ * c0) := by field_simp
  have h0 := (prime_sum_tendsto G hG hR0 hR).sub hD
  rw [sub_zero] at h0
  refine h0.congr fun T => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : T ^ δ T ≤ (q:ℝ)
  · rw [if_pos h, if_neg (not_lt.mpr h)]; ring
  · rw [if_neg h, if_pos (not_le.mp h)]; ring

/-- Mertens for pairs of distinct primes with both primes at least `T^δ(T)`, `δ(T) → 0`. -/
theorem pair_sum_cut_tendsto (G : (Fin 2 → ℝ) → ℝ) (hG : FnRegular G) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ u, G u ≠ 0 → ∀ i, u i ≤ R) (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ ^ 2 * ∑ w ∈ distinctPrimeTuples 2 (T ^ R),
      c2 (w 0) * c2 (w 1) * ((if T ^ δ T ≤ (w 0 : ℝ) ∧ T ^ δ T ≤ (w 1 : ℝ) then 1 else 0) *
        G (fun i => un T (w i)))) atTop (𝓝 (∫ u in Set.Ici (0 : Fin 2 → ℝ), G u)) := by
  obtain ⟨C, hC⟩ := hG.bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set c0 : ℝ := Real.log 4 + 4 + E0 with hc0
  -- the two removed parts
  let ω1 : ℝ → Fin 2 → ℕ → ℝ := fun T i q =>
    if i = 0 then (if (q:ℝ) < T ^ δ T then c2 q else 0) else c2 q
  let ω2 : ℝ → Fin 2 → ℕ → ℝ := fun T i q =>
    if i = 0 then c2 q else (if (q:ℝ) < T ^ δ T then c2 q else 0)
  let H2 : ℝ → (Fin 2 → ℕ) → ℝ := fun T w =>
    (if T ^ δ T ≤ (w 0 : ℝ) then 1 else 0) * G (fun i => un T (w i))
  have hH2 : ∀ T w, |H2 T w| ≤ C := by
    intro T w
    change |(if T ^ δ T ≤ (w 0 : ℝ) then (1:ℝ) else 0) * G (fun i => un T (w i))| ≤ C
    split_ifs
    · rw [one_mul]; exact hC _
    · rw [zero_mul, abs_zero]; exact hC0
  have hinv : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hmax : Tendsto (fun T : ℝ => max (δ T) 0) atTop (𝓝 0) := by
    simpa using hδ.max (tendsto_const_nhds (x := (0:ℝ)))
  have hlim : Tendsto (fun T : ℝ => C * ((max (δ T) 0 + (Real.log T)⁻¹ * c0) *
      (R + (Real.log T)⁻¹ * c0))) atTop (𝓝 0) := by
    simpa using ((hmax.add (hinv.mul_const c0)).mul
      ((tendsto_const_nhds (x := R)).add (hinv.mul_const c0))).const_mul C
  have hbound : ∀ (ω : ℝ → Fin 2 → ℕ → ℝ) (H : ℝ → (Fin 2 → ℕ) → ℝ), (∀ T w, |H T w| ≤ C) →
      (∀ T, 1 < T → (∏ i, ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, |ω T i q|) ≤
        (max (δ T) 0 * Real.log T + c0) * (R * Real.log T + c0)) →
      Tendsto (fun T : ℝ => (Real.log T)⁻¹ ^ 2 * ∑ w ∈ distinctPrimeTuples 2 (T ^ R),
        (∏ i, ω T i (w i)) * H T w) atTop (𝓝 0) := by
    intro ω H hH hω
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have hL : 0 < Real.log T := Real.log_pos hT
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (inv_pos.mpr hL).le 2)]
    have h1 := abs_sum_dpt_le 2 (T ^ R) (ω T) (H T) hC0 (hH T)
    calc (Real.log T)⁻¹ ^ 2 * |∑ w ∈ distinctPrimeTuples 2 (T ^ R), (∏ i, ω T i (w i)) * H T w|
        ≤ (Real.log T)⁻¹ ^ 2 * (C * ((max (δ T) 0 * Real.log T + c0) * (R * Real.log T + c0))) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left (hω T hT) hC0)) (pow_nonneg (inv_pos.mpr hL).le 2)
      _ = C * ((max (δ T) 0 + (Real.log T)⁻¹ * c0) * (R + (Real.log T)⁻¹ * c0)) := by
          field_simp
  have hD1 := hbound ω1 (fun T w => G (fun i => un T (w i))) (fun T w => hC _) (by
    intro T hT
    rw [Fin.prod_univ_two]
    have h1 : ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, |ω1 T 0 q| ≤
        max (δ T) 0 * Real.log T + c0 := sum_c2_small_le hT
    have h2 : ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, |ω1 T 1 q| ≤
        R * Real.log T + c0 := sum_c2_le hT hR0
    exact mul_le_mul h1 h2 (Finset.sum_nonneg fun q _ => abs_nonneg _)
      ((Finset.sum_nonneg fun q _ => abs_nonneg _).trans h1))
  have hD2 := hbound ω2 H2 hH2 (by
    intro T hT
    rw [Fin.prod_univ_two, mul_comm]
    have h1 : ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, |ω2 T 1 q| ≤
        max (δ T) 0 * Real.log T + c0 := sum_c2_small_le hT
    have h2 : ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, |ω2 T 0 q| ≤
        R * Real.log T + c0 := sum_c2_le hT hR0
    exact mul_le_mul h1 h2 (Finset.sum_nonneg fun q _ => abs_nonneg _)
      ((Finset.sum_nonneg fun q _ => abs_nonneg _).trans h1))
  have h0 := ((c2_mertens 2 G hG hR0 hR).sub hD1).sub hD2
  rw [sub_zero, sub_zero] at h0
  refine h0.congr fun T => ?_
  rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Fin.prod_univ_two]
  change c2 (w 0) * c2 (w 1) * G (fun i => un T (w i)) -
      (if ((w 0 : ℕ) : ℝ) < T ^ δ T then c2 (w 0) else 0) * c2 (w 1) * G (fun i => un T (w i)) -
      c2 (w 0) * (if ((w 1 : ℕ) : ℝ) < T ^ δ T then c2 (w 1) else 0) *
        ((if T ^ δ T ≤ (w 0 : ℝ) then 1 else 0) * G (fun i => un T (w i))) = _
  by_cases ha : T ^ δ T ≤ (w 0 : ℝ) <;> by_cases hb : T ^ δ T ≤ (w 1 : ℝ)
  · rw [if_neg (not_lt.mpr ha), if_neg (not_lt.mpr hb), if_pos ha, if_pos ⟨ha, hb⟩]; ring
  · rw [if_neg (not_lt.mpr ha), if_pos (not_le.mp hb), if_pos ha, if_neg (fun h => hb h.2)]; ring
  · rw [if_pos (not_le.mp ha), if_neg (not_lt.mpr hb), if_neg ha, if_neg (fun h => ha h.1)]; ring
  · rw [if_pos (not_le.mp ha), if_pos (not_le.mp hb), if_neg ha, if_neg (fun h => ha h.1)]; ring

#print axioms c2_mertens
#print axioms prime_sum_cut_tendsto
#print axioms pair_sum_cut_tendsto
end Frontier580
end
