/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Limits of the finite main term of the squarefree part, for a regular kernel in one or two
   prime variables with the primes below `T^δ(T)` removed, `δ(T) → 0`:
   * one variable: `∫ K(u) u (u/2 - 1) du - θ/(n+2) ∫ K(u) u du`;
   * two variables (symmetric kernel): `(1/2) ∫∫ K(u,v) u v du dv`.
   Here `θ` is the length and `n + 1` the taper power of the mollifier. The integrals are over
   the positive orthant. -/
import ShortMainTerm
noncomputable section
open MeasureTheory Filter Topology Distinct67 Distinct67.WPB.MB Distinct67.WPD.MMAux
open BHB (Krange ymol)
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

/-- One-variable kernels. -/
theorem mainSum_one_tendsto (n : ℕ) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 ≤ R) (K : (Fin 1 → ℝ) → ℝ)
    (hK : FnRegular K) (hKR : ∀ u, K u ≠ 0 → ∑ i, u i ≤ R) (δ : ℝ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun T : ℝ =>
      mainSum θ R T (molB n θ T) (bigCoef (T ^ δ T) (WPD.kernCoef 1 K T))) atTop
      (𝓝 ((∫ x in Set.Ici (0 : Fin 1 → ℝ), K x * (x 0 * (x 0 / 2 - 1))) -
        θ / ((n:ℝ) + 2) * ∫ x in Set.Ici (0 : Fin 1 → ℝ), K x * x 0)) := by
  have hP : Polynomial.eval 0 (Polynomial.X ^ (n + 1) : Polynomial ℝ) = 0 := by simp
  obtain ⟨CK, hCK⟩ := hK.bdd
  have hCK0 : 0 ≤ CK := (abs_nonneg _).trans (hCK 0)
  obtain ⟨R₀, hR₀⟩ := hK.supp
  have hsupp : ∀ x, K x ≠ 0 → ∀ i : Fin 1, 0 ≤ x i ∧ x i ≤ R := by
    intro x hx i
    refine ⟨(hR₀ x hx i).1, ?_⟩
    have h := hKR x hx
    rw [Fin.sum_univ_one] at h
    rw [Fin.eq_zero i]
    exact h
  -- the three functions
  set G1 : (Fin 1 → ℝ) → ℝ := fun x => K x * (x 0 * (x 0 / 2 - 1)) with hG1def
  set Ga : (Fin 1 → ℝ) → ℝ := fun x => K x * x 0 with hGadef
  set Gb : (Fin 1 → ℝ) → ℝ := fun x => ind (x 0) * (-Pc (Polynomial.X ^ (n + 1)) θ (x 0)) with hGbdef
  have hG1 : FnRegular G1 :=
    fnRegular_of_mul hK.meas hCK hK.ae_cont (B := fun x : Fin 1 → ℝ => x 0 * (x 0 / 2 - 1))
      (by fun_prop) (R := R) (fun x hx i => hsupp x (left_ne_zero_of_mul hx) i)
  have hGa : FnRegular Ga :=
    fnRegular_of_mul hK.meas hCK hK.ae_cont (B := fun x : Fin 1 → ℝ => x 0)
      (by fun_prop) (R := R) (fun x hx i => hsupp x (left_ne_zero_of_mul hx) i)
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
  have hA := prime_sum_cut_tendsto G1 hG1 hR
    (fun u hu i => (hsupp u (left_ne_zero_of_mul hu) i).2) δ hδ
  have ha := prime_sum_cut_tendsto Ga hGa hR
    (fun u hu i => (hsupp u (left_ne_zero_of_mul hu) i).2) δ hδ
  have hb : Tendsto (fun T : ℝ => (Real.log T)⁻¹ *
      ∑ p ∈ (Finset.Icc 1 ⌊T ^ θ⌋₊).filter Nat.Prime, c2 p * Gb (fun _ => un T p)) atTop
      (𝓝 (-(θ / ((n:ℝ) + 2)))) := by
    have h := prime_sum_tendsto Gb hGb hθ.le (fun u hu i => by
      rw [Fin.eq_zero i]
      by_contra h
      exact right_ne_zero_of_mul hu (by rw [Pc_eq_zero hP hθ (not_le.mp h).le, neg_zero]))
    rwa [show (∫ u in Set.Ici (0 : Fin 1 → ℝ), Gb u) = -(θ / ((n:ℝ) + 2)) from
      integral_taper n hθ] at h
  -- the diagonal
  set c0 : ℝ := Real.log 4 + 4 + E0 with hc0
  have hdiag : Tendsto (fun T : ℝ => (Real.log T)⁻¹ ^ 2 *
      ∑ q ∈ (Krange R T).filter Nat.Prime, bigCoef (T ^ δ T) (WPD.kernCoef 1 K T) q *
        (if q ∈ (Krange θ T).filter Nat.Prime then molB n θ T q * (c2 q * c2 q) else 0)) atTop
      (𝓝 0) := by
    have hinv : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have hlim : Tendsto (fun T : ℝ => R * CK * (R * (Real.log T)⁻¹ + c0 * (Real.log T)⁻¹ ^ 2))
        atTop (𝓝 0) := by
      simpa using ((hinv.const_mul R).add ((hinv.pow 2).const_mul c0)).const_mul (R * CK)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    have hL : 0 < Real.log T := Real.log_pos hT
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (inv_pos.mpr hL).le 2)]
    have hterm : ∀ q ∈ (Krange R T).filter Nat.Prime,
        |bigCoef (T ^ δ T) (WPD.kernCoef 1 K T) q *
          (if q ∈ (Krange θ T).filter Nat.Prime then molB n θ T q * (c2 q * c2 q) else 0)| ≤
        R * CK * |c2 q| := by
      intro q hq
      obtain ⟨hqR, hqp⟩ := Finset.mem_filter.mp hq
      have hc0' : 0 ≤ c2 q := c2_nonneg hqp
      have hc1 : c2 q ≤ 1 := c2_le_one hqp
      have h1 : |bigCoef (T ^ δ T) (WPD.kernCoef 1 K T) q| ≤ R * CK := by
        refine (abs_bigCoef_le _ _ q).trans ?_
        rw [kern_one_prime K T hqp, abs_mul, abs_of_nonneg (un_nonneg' hT q)]
        exact mul_le_mul (un_le_of_mem hT hqR) (hCK _) (abs_nonneg _) hR
      have h2 : |if q ∈ (Krange θ T).filter Nat.Prime then molB n θ T q * (c2 q * c2 q) else 0| ≤
          |c2 q| := by
        split_ifs with hmem
        · rw [abs_mul, abs_mul, abs_of_nonneg hc0']
          have hb1 := abs_molB_le_one n hθ hT (Finset.mem_filter.mp hmem).1
          calc |molB n θ T q| * (c2 q * c2 q) ≤ 1 * (c2 q * 1) :=
                mul_le_mul hb1 (mul_le_mul_of_nonneg_left hc1 hc0') (mul_nonneg hc0' hc0')
                  zero_le_one
            _ = c2 q := by ring
        · rw [abs_zero]; exact abs_nonneg _
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hR hCK0)
    have hsum : |∑ q ∈ (Krange R T).filter Nat.Prime, bigCoef (T ^ δ T) (WPD.kernCoef 1 K T) q *
        (if q ∈ (Krange θ T).filter Nat.Prime then molB n θ T q * (c2 q * c2 q) else 0)| ≤
        R * CK * (R * Real.log T + c0) := by
      calc _ ≤ ∑ q ∈ (Krange R T).filter Nat.Prime, R * CK * |c2 q| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
        _ = R * CK * ∑ q ∈ (Krange R T).filter Nat.Prime, |c2 q| := by rw [Finset.mul_sum]
        _ ≤ R * CK * (R * Real.log T + c0) :=
            mul_le_mul_of_nonneg_left (sum_c2_le hT hR) (mul_nonneg hR hCK0)
    calc (Real.log T)⁻¹ ^ 2 * |∑ q ∈ (Krange R T).filter Nat.Prime,
          bigCoef (T ^ δ T) (WPD.kernCoef 1 K T) q *
            (if q ∈ (Krange θ T).filter Nat.Prime then molB n θ T q * (c2 q * c2 q) else 0)|
        ≤ (Real.log T)⁻¹ ^ 2 * (R * CK * (R * Real.log T + c0)) :=
          mul_le_mul_of_nonneg_left hsum (pow_nonneg (inv_pos.mpr hL).le 2)
      _ = R * CK * (R * (Real.log T)⁻¹ + c0 * (Real.log T)⁻¹ ^ 2) := by field_simp
  -- assemble
  have h := (hA.add (ha.mul hb)).sub hdiag
  have e : (∫ u in Set.Ici (0 : Fin 1 → ℝ), G1 u) +
      (∫ u in Set.Ici (0 : Fin 1 → ℝ), Ga u) * -(θ / ((n:ℝ) + 2)) - 0 =
      (∫ x in Set.Ici (0 : Fin 1 → ℝ), K x * (x 0 * (x 0 / 2 - 1))) -
        θ / ((n:ℝ) + 2) * ∫ x in Set.Ici (0 : Fin 1 → ℝ), K x * x 0 := by
    simp only [hG1def, hGadef]
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  symm
  have hL : 0 < Real.log T := Real.log_pos hT
  set Y := T ^ δ T with hY
  set a := bigCoef Y (WPD.kernCoef 1 K T) with hadef
  set b := molB n θ T with hbdef
  have haq : ∀ q : ℕ, q.Prime →
      a q = (if Y ≤ (q:ℝ) then 1 else 0) * (un T q * K (fun _ => un T q)) := fun q hq => by
    rw [hadef, big_prime Y _ hq, kern_one_prime K T hq]
  have hbp : ∀ p : ℕ, p.Prime → b p = Gb (fun _ => un T p) := fun p hp => by
    rw [hbdef, molB_prime n θ T hp, hGbdef]
    simp only []
    rw [ind_of_nonneg (un_nonneg' hT p), one_mul, Pc_eq hP hθ (un_nonneg' hT p)]
  rw [mainSum_one hT hθ.le b a (fun k hk => molB_squarefree hk)
    (fun m hm => WPD.DeltaAux.card_of_kernCoef_ne_zero (bigCoef_ne_zero hm).1),
    hbdef, molB_one n hθ.le T, one_mul, ← hbdef]
  -- first term
  have t1 : ∑ q ∈ (Krange R T).filter Nat.Prime, a q * cexp T q 1 =
      Real.log T * ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
        c2 q * ((if T ^ δ T ≤ (q:ℝ) then 1 else 0) * G1 (fun _ => un T q)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqp := (Finset.mem_filter.mp hq).2
    have hlog : Real.log (q:ℝ) = un T q * Real.log T := by
      unfold un; field_simp
    rw [haq q hqp, cexp_prime T hqp, hlog, hG1def]
    simp only []
    ring
  -- second term
  have t2 : ∑ q ∈ (Krange R T).filter Nat.Prime, a q *
        ∑ p ∈ (Krange θ T).filter Nat.Prime, (if p = q then 0 else b p * (c2 p * c2 q)) =
      (∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
          c2 q * ((if T ^ δ T ≤ (q:ℝ) then 1 else 0) * Ga (fun _ => un T q))) *
        (∑ p ∈ (Finset.Icc 1 ⌊T ^ θ⌋₊).filter Nat.Prime, c2 p * Gb (fun _ => un T p)) -
      ∑ q ∈ (Krange R T).filter Nat.Prime, a q *
        (if q ∈ (Krange θ T).filter Nat.Prime then b q * (c2 q * c2 q) else 0) := by
    have hin : ∀ q : ℕ, ∑ p ∈ (Krange θ T).filter Nat.Prime,
        (if p = q then 0 else b p * (c2 p * c2 q)) =
        c2 q * (∑ p ∈ (Finset.Icc 1 ⌊T ^ θ⌋₊).filter Nat.Prime, c2 p * Gb (fun _ => un T p)) -
          (if q ∈ (Krange θ T).filter Nat.Prime then b q * (c2 q * c2 q) else 0) := by
      intro q
      have s1 : ∑ p ∈ (Krange θ T).filter Nat.Prime, (if p = q then 0 else b p * (c2 p * c2 q)) =
          ∑ p ∈ (Krange θ T).filter Nat.Prime, (b p * (c2 p * c2 q) -
            (if p = q then b p * (c2 p * c2 q) else 0)) :=
        Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      rw [s1, Finset.sum_sub_distrib, Finset.sum_ite_eq' ((Krange θ T).filter Nat.Prime) q
        (fun p => b p * (c2 p * c2 q))]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← hbp p (Finset.mem_filter.mp hp).2]
      ring
    simp_rw [hin, mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [haq q (Finset.mem_filter.mp hq).2, hGadef]
    simp only []
    ring
  rw [t1, t2]
  field_simp
  ring

/-- Two-variable symmetric kernels. -/
theorem mainSum_two_tendsto (n : ℕ) {θ R : ℝ} (hθ : 0 < θ) (hR : 0 ≤ R) (K : (Fin 2 → ℝ) → ℝ)
    (hK : FnRegular K) (hKs : FnSymm K) (hKR : ∀ u, K u ≠ 0 → ∑ i, u i ≤ R) (δ : ℝ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun T : ℝ =>
      mainSum θ R T (molB n θ T) (bigCoef (T ^ δ T) (WPD.kernCoef 2 K T))) atTop
      (𝓝 ((2:ℝ)⁻¹ * ∫ x in Set.Ici (0 : Fin 2 → ℝ), K x * (x 0 * x 1))) := by
  obtain ⟨CK, hCK⟩ := hK.bdd
  obtain ⟨R₀, hR₀⟩ := hK.supp
  have hsupp : ∀ x, K x ≠ 0 → ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ R := by
    intro x hx i
    refine ⟨(hR₀ x hx i).1, ?_⟩
    exact (Finset.single_le_sum (fun j _ => (hR₀ x hx j).1) (Finset.mem_univ i)).trans (hKR x hx)
  set G3 : (Fin 2 → ℝ) → ℝ := fun x => K x * (x 0 * x 1) with hG3def
  have hG3 : FnRegular G3 :=
    fnRegular_of_mul hK.meas hCK hK.ae_cont (B := fun x : Fin 2 → ℝ => x 0 * x 1)
      (by fun_prop) (R := R) (fun x hx i => hsupp x (left_ne_zero_of_mul hx) i)
  have h := (pair_sum_cut_tendsto G3 hG3 hR
    (fun u hu i => (hsupp u (left_ne_zero_of_mul hu) i).2) δ hδ).const_mul ((2:ℝ)⁻¹)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  symm
  set Y := T ^ δ T with hY
  set a := bigCoef Y (WPD.kernCoef 2 K T) with hadef
  have hacard : ∀ m, a m ≠ 0 → Squarefree m ∧ m.primeFactors.card = 2 := fun m hm =>
    WPD.DeltaAux.card_of_kernCoef_ne_zero (bigCoef_ne_zero hm).1
  rw [mainSum_ge_two hT hθ.le (molB n θ T) a (fun m hm => (hacard m hm).2.ge),
    molB_one n hθ.le T, one_mul]
  set F : ℕ → ℝ := fun m => a m * cexp T m 1 with hFdef
  have h2 := sum_dpt_prod 2 ⌊T ^ R⌋₊ (T ^ R) le_rfl F (fun p _ hne =>
    (WPD.DeltaAux.kernCoef_supp hKR hT (bigCoef_ne_zero (left_ne_zero_of_mul hne)).1).2)
  have h3 : ∑ m ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter
      (fun m => Squarefree m ∧ m.primeFactors.card = 2), F m =
      ∑ m ∈ Finset.Icc 1 ⌊T ^ R⌋₊, F m :=
    Finset.sum_filter_of_ne fun m _ hne => hacard m (left_ne_zero_of_mul hne)
  rw [h3] at h2
  have h4 : ∑ m ∈ Krange R T, a m * cexp T m 1 =
      (2:ℝ)⁻¹ * ∑ p ∈ distinctPrimeTuples 2 (T ^ R), F (∏ i, p i) := by
    rw [h2]
    have : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [this]
    change ∑ m ∈ Finset.Icc 1 ⌊T ^ R⌋₊, F m = _
    field_simp
  rw [h4]
  have h5 : ∑ p ∈ distinctPrimeTuples 2 (T ^ R), F (∏ i, p i) =
      ∑ w ∈ distinctPrimeTuples 2 (T ^ R), c2 (w 0) * c2 (w 1) *
        ((if T ^ δ T ≤ (w 0 : ℝ) ∧ T ^ δ T ≤ (w 1 : ℝ) then 1 else 0) *
          G3 (fun i => un T (w i))) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨hw1, hinj⟩ := mem_dpt.mp hw
    have hpr : ∀ i, (w i).Prime := fun i => (hw1 i).2
    have hne : w 0 ≠ w 1 := hinj.ne (by decide)
    rw [Fin.prod_univ_two, hFdef]
    simp only []
    rw [hadef, big_pair Y _ hpr, kern_two_pair K hKs T hinj hpr,
      cexp_two_primes T (hpr 0) (hpr 1) hne, hG3def]
    simp only []
    ring
  rw [h5]
  ring

#print axioms mainSum_one_tendsto
#print axioms mainSum_two_tendsto
end Frontier580
end
