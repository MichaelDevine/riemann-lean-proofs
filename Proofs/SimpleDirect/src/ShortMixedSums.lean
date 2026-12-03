/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Further prime sums for the triple main term: one prime with the weight `log p / p` (the
   conjugated prime carries `a_p / p`), with and without the cut of the small primes; pairs of
   distinct primes with the weights `log p / p` and `log t / (t - 1)`; the sum of the mollifier
   coefficients over the primes. All from the public Mertens theorem for distinct prime tuples. -/
import ShortMixedBound
noncomputable section
open MeasureTheory Filter Topology Distinct67 Distinct67.WPB.MB Distinct67.WPD.MMAux
open BHB (Krange ymol)
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

/-- Mertens for one prime with the weight `log p / p`. -/
theorem lam_prime_sum_tendsto (G : (Fin 1 → ℝ) → ℝ) (hG : FnRegular G) {R : ℝ}
    (hR : ∀ u, G u ≠ 0 → ∀ i, u i ≤ R) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ * ∑ p ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
      lam p * G (fun _ => un T p)) atTop (𝓝 (∫ u in Set.Ici (0 : Fin 1 → ℝ), G u)) := by
  refine (mertens_all 1 G hG R hR).congr fun T => ?_
  rw [pow_one, msum, ← sum_dpt_one (T ^ R) (fun q => lam q * G (fun _ => un T q))]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fin.prod_univ_one]
  simp only [lam]
  congr 2
  funext i
  rw [Fin.eq_zero i]

theorem sum_lam_small_le {T R δ : ℝ} (hT : 1 < T) :
    ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, |if (q:ℝ) < T ^ δ then lam q else 0| ≤
      max δ 0 * Real.log T + (Real.log 4 + 4) := by
  have h1 : ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime, |if (q:ℝ) < T ^ δ then lam q else 0| =
      ∑ q ∈ ((Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime).filter (fun q : ℕ => (q:ℝ) < T ^ δ),
        |lam q| := by
    rw [Finset.sum_filter (fun q : ℕ => (q:ℝ) < T ^ δ) (fun q => |lam q|)]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [h1]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => abs_nonneg _))
    (sum_lam_le hT (le_max_right δ 0))
  intro q hq
  obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
  obtain ⟨hq3, hq4⟩ := Finset.mem_filter.mp hq1
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq3).1, Nat.le_floor ?_⟩, hq4⟩
  exact hq2.le.trans (Real.rpow_le_rpow_of_exponent_le hT.le (le_max_left δ 0))

/-- The same with the primes below `T^δ(T)` removed, `δ(T) → 0`. -/
theorem lam_prime_sum_cut_tendsto (G : (Fin 1 → ℝ) → ℝ) (hG : FnRegular G) {R : ℝ}
    (hR : ∀ u, G u ≠ 0 → ∀ i, u i ≤ R) (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ * ∑ p ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
      lam p * ((if T ^ δ T ≤ (p:ℝ) then 1 else 0) * G (fun _ => un T p))) atTop
      (𝓝 (∫ u in Set.Ici (0 : Fin 1 → ℝ), G u)) := by
  obtain ⟨C, hC⟩ := hG.bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set c0 : ℝ := Real.log 4 + 4 with hc0
  have hD : Tendsto (fun T : ℝ => (Real.log T)⁻¹ * ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
      (if (q:ℝ) < T ^ δ T then lam q else 0) * G (fun _ => un T q)) atTop (𝓝 0) := by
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
        (if (q:ℝ) < T ^ δ T then lam q else 0) * G (fun _ => un T q)| ≤
        C * (max (δ T) 0 * Real.log T + c0) := by
      calc |∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
            (if (q:ℝ) < T ^ δ T then lam q else 0) * G (fun _ => un T q)|
          ≤ ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
              |if (q:ℝ) < T ^ δ T then lam q else 0| * C := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
        _ = C * ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
              |if (q:ℝ) < T ^ δ T then lam q else 0| := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => mul_comm _ _
        _ ≤ C * (max (δ T) 0 * Real.log T + c0) :=
            mul_le_mul_of_nonneg_left (sum_lam_small_le hT) hC0
    calc (Real.log T)⁻¹ * |∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
          (if (q:ℝ) < T ^ δ T then lam q else 0) * G (fun _ => un T q)|
        ≤ (Real.log T)⁻¹ * (C * (max (δ T) 0 * Real.log T + c0)) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hL).le
      _ = C * (max (δ T) 0 + (Real.log T)⁻¹ * c0) := by field_simp
  have h0 := (lam_prime_sum_tendsto G hG hR).sub hD
  rw [sub_zero] at h0
  refine h0.congr fun T => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : T ^ δ T ≤ (q:ℝ)
  · rw [if_pos h, if_neg (not_lt.mpr h)]; ring
  · rw [if_neg h, if_pos (not_le.mp h)]; ring

/-- A sum over the two-element distinct prime tuples is a double sum over the primes. -/
theorem sum_dpt_two (Y : ℝ) (F : ℕ → ℕ → ℝ) :
    ∑ w ∈ distinctPrimeTuples 2 Y, F (w 0) (w 1) =
      ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, ∑ t ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
        (if t = p then 0 else F p t) := by
  set P := (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime with hP
  have h1 : ∑ p ∈ P, ∑ t ∈ P, (if t = p then 0 else F p t) =
      ∑ x ∈ (P ×ˢ P).filter (fun x => x.2 ≠ x.1), F x.1 x.2 := by
    rw [Finset.sum_filter (fun x : ℕ × ℕ => x.2 ≠ x.1) (fun x => F x.1 x.2), Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t = p
    · rw [if_pos h, if_neg (not_not.mpr h)]
    · rw [if_neg h, if_pos h]
  rw [h1]
  refine Finset.sum_bij (fun w _ => (w 0, w 1)) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨h, hinj⟩ := mem_dpt.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (h 0).1, (h 0).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (h 1).1, (h 1).2⟩⟩, ?_⟩
    exact fun h01 => absurd (hinj h01) (by decide)
  · intro w _ w' _ h
    funext i
    have h0 : w 0 = w' 0 := congrArg Prod.fst h
    have h1' : w 1 = w' 1 := congrArg Prod.snd h
    fin_cases i
    · exact h0
    · exact h1'
  · intro x hx
    obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hprod
    obtain ⟨hx1a, hx1b⟩ := Finset.mem_filter.mp hx1
    obtain ⟨hx2a, hx2b⟩ := Finset.mem_filter.mp hx2
    refine ⟨![x.1, x.2], mem_dpt.mpr ⟨?_, ?_⟩, rfl⟩
    · intro i
      fin_cases i
      · exact ⟨Finset.mem_Icc.mp hx1a, hx1b⟩
      · exact ⟨Finset.mem_Icc.mp hx2a, hx2b⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij.symm hne
      · exact absurd hij hne
      · rfl
  · intro w _
    rfl

/-- Mertens for pairs of distinct primes with the weights `log p / p` and `log t / (t - 1)`. -/
theorem lam_c2_pair_tendsto (G : (Fin 2 → ℝ) → ℝ) (hG : FnRegular G) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ u, G u ≠ 0 → ∀ i, u i ≤ R) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ ^ 2 * ∑ w ∈ distinctPrimeTuples 2 (T ^ R),
      lam (w 0) * c2 (w 1) * G (fun i => un T (w i))) atTop
      (𝓝 (∫ u in Set.Ici (0 : Fin 2 → ℝ), G u)) := by
  have hM := mertens_all 2 G hG R hR
  obtain ⟨C, hC⟩ := hG.bdd
  have hE := err_tendsto 2 (fun i q => dl 1 i q) (fun i N => sum_dl_le 1 i N) G hC hR0
  have := hM.add hE
  rw [add_zero] at this
  refine this.congr fun T => ?_
  simp only [msum]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  have hpr : ∀ i, (w i).Prime := fun i => ((mem_dpt.mp hw).1 i).2
  have h0 : dl 1 (0 : Fin 2) (w 0) = 0 := by simp [dl]
  have h1 : dl 1 (1 : Fin 2) (w 1) = eps (w 1) := by simp [dl]
  simp only [Fin.prod_univ_two]
  rw [h0, h1, add_zero, lam_add_eps (hpr 1)]
  simp only [lam]
  ring

/-- The mollifier coefficient at a product of two primes. -/
theorem molB_two_primes (n : ℕ) {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) {p t : ℕ} (hp : p.Prime)
    (ht : t.Prime) :
    molB n θ T (p * t) =
      if t = p then 0 else Pc (Polynomial.X ^ (n + 1)) θ (un T p + un T t) := by
  have hP : Polynomial.eval 0 (Polynomial.X ^ (n + 1) : Polynomial ℝ) = 0 := by simp
  by_cases h : t = p
  · rw [if_pos h]
    by_contra hne
    have hs := molB_squarefree hne
    rw [h] at hs
    exact hp.ne_one (Nat.isUnit_iff.mp (hs p dvd_rfl))
  · rw [if_neg h]
    have hcop : Nat.Coprime p t := (Nat.coprime_primes hp ht).mpr (Ne.symm h)
    have hμ : ArithmeticFunction.moebius (p * t) = 1 := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime ht]
      norm_num
    have hun : un T (p * t) = un T p + un T t := Frontier580.un_mul hp.one_lt.le ht.one_lt.le
    have h0 : 0 ≤ un T p + un T t := add_nonneg (un_nonneg' hT p) (un_nonneg' hT t)
    unfold molB WPD.molCoef
    rw [hμ, hun, Pc_eq hP hθ h0]
    simp

/-- The mollifier coefficient at a prime, as the clipped taper. -/
theorem molB_prime_Pc (n : ℕ) {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) {p : ℕ} (hp : p.Prime) :
    molB n θ T p = -Pc (Polynomial.X ^ (n + 1)) θ (un T p) := by
  have hP : Polynomial.eval 0 (Polynomial.X ^ (n + 1) : Polynomial ℝ) = 0 := by simp
  rw [molB_prime n θ T hp, Pc_eq hP hθ (un_nonneg' hT p)]

/-- The sum of the mollifier coefficients over the primes, with the weights `log t / (t - 1)`. -/
theorem taper_sum_tendsto (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ * ∑ t ∈ (Krange θ T).filter Nat.Prime,
      molB n θ T t * c2 t) atTop (𝓝 (-(θ / ((n:ℝ) + 2)))) := by
  have hP : Polynomial.eval 0 (Polynomial.X ^ (n + 1) : Polynomial ℝ) = 0 := by simp
  set Gb : (Fin 1 → ℝ) → ℝ := fun x => ind (x 0) * (-Pc (Polynomial.X ^ (n + 1)) θ (x 0)) with hGbdef
  have hGb : FnRegular Gb := by
    refine fnRegular_of_mul (A := fun x : Fin 1 → ℝ => ind (x 0))
      (B := fun x : Fin 1 → ℝ => -Pc (Polynomial.X ^ (n + 1)) θ (x 0))
      (ind_measurable.comp (measurable_pi_apply 0)) (CA := 1) ?_ ?_ ?_ (R := θ) ?_
    · intro x
      rw [abs_of_nonneg (ind_nonneg _)]
      exact ind_le_one _
    · filter_upwards [ae_coord_ne_zero (0 : Fin 1)] with x hx
      exact ContinuousAt.comp (f := fun y : Fin 1 → ℝ => y 0) (g := ind) (ind_continuousAt hx)
        (continuous_apply 0).continuousAt
    · exact ((Pc_continuous _ θ).comp (continuous_apply 0)).neg
    · intro x hx i
      rw [Fin.eq_zero i]
      have h1 : ind (x 0) ≠ 0 := left_ne_zero_of_mul hx
      have h2 : -Pc (Polynomial.X ^ (n + 1)) θ (x 0) ≠ 0 := right_ne_zero_of_mul hx
      constructor
      · by_contra h
        exact h1 (ind_of_neg (not_le.mp h))
      · by_contra h
        exact h2 (by rw [Pc_eq_zero hP hθ (not_le.mp h).le, neg_zero])
  have h := prime_sum_tendsto Gb hGb hθ.le (fun u hu i => by
    rw [Fin.eq_zero i]
    by_contra h
    exact right_ne_zero_of_mul hu (by rw [Pc_eq_zero hP hθ (not_le.mp h).le, neg_zero]))
  rw [show (∫ u in Set.Ici (0 : Fin 1 → ℝ), Gb u) = -(θ / ((n:ℝ) + 2)) from
    integral_taper n hθ] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have htp := (Finset.mem_filter.mp ht).2
  rw [molB_prime_Pc n hθ hT htp, hGbdef]
  simp only []
  rw [ind_of_nonneg (un_nonneg' hT t)]
  ring

#print axioms lam_prime_sum_cut_tendsto
#print axioms sum_dpt_two
#print axioms lam_c2_pair_tendsto
#print axioms taper_sum_tendsto
end Frontier580
end
