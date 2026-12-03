/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The finite main term `mainSum` of the squarefree part, for the mollifier of taper power
   `n + 1` and length `θ` against the big-prime part of a kernel polynomial in `r` prime
   variables. `mainSum` is regrouped by the kernel index `m` and the coprime mollifier index
   `k`; the Ramanujan coefficient of `k m` against `1` vanishes unless `k m` is squarefree with at
   most two primes. Hence
   * `r = 1`: `k = 1` or `k` a prime different from `m`. The limit is
     `∫ K(u) u (u/2 - 1) du - θ/(n+2) ∫ K(u) u du`;
   * `r = 2`: `k = 1`. The limit is `(1/2) ∫∫ K(u,v) u v du dv`;
   * `r ≥ 3`: `mainSum = 0`.
   The limits are the Mertens sums of `ShortPrimeSums`. -/
import ShortPrimeSums
import MixedBetaIntegral
noncomputable section
open MeasureTheory Filter Topology Distinct67 Distinct67.WPB.MB Distinct67.WPD.MMAux
open BHB (Krange ymol)
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

/-! ### Elementary facts -/

theorem one_mem_Krange {θ T : ℝ} (hT : 1 < T) (hθ : 0 ≤ θ) : 1 ∈ Krange θ T := by
  rw [Krange, Finset.mem_Icc]
  refine ⟨le_rfl, Nat.le_floor ?_⟩
  simpa [ymol] using Real.one_le_rpow hT.le hθ

theorem prime_of_card_one {m : ℕ} (hsq : Squarefree m) (hc : m.primeFactors.card = 1) :
    m.Prime := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
  have h := Nat.prod_primeFactors_of_squarefree hsq
  rw [hp, Finset.prod_singleton] at h
  have hpm : p ∈ m.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
  rw [← h]
  exact Nat.prime_of_mem_primeFactors hpm

theorem eq_one_of_card_zero {k : ℕ} (hk : 1 ≤ k) (hc : k.primeFactors.card = 0) : k = 1 := by
  rcases Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp hc) with h | h <;> omega

theorem ckn_one_right (T : ℝ) (k : ℕ) : WPD.ckn T k 1 = cexp T k 1 := by
  rw [ckn_eq, Nat.gcd_one_right, Nat.div_one, Nat.div_one]

theorem cexp_prime (T : ℝ) {q : ℕ} (hq : q.Prime) :
    cexp T q 1 = c2 q * (Real.log q / 2 - Real.log T) := by
  unfold cexp c2
  rw [if_neg hq.ne_one, if_pos hq, Nat.cast_one, Real.log_one]
  ring

theorem cexp_two_primes (T : ℝ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    cexp T (p * q) 1 = c2 p * c2 q := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hne1 : p * q ≠ 1 := by
    have := hp.two_le; have := hq.two_le; nlinarith
  have hnp : ¬ (p * q).Prime := Nat.not_prime_mul hp.ne_one hq.ne_one
  have hsq : Squarefree (p * q) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop, hp.prime.squarefree, hq.prime.squarefree⟩
  have hpf : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    rfl
  unfold cexp
  rw [if_neg hne1, if_neg hnp, if_pos ⟨hsq, by rw [hpf, Finset.card_pair hpq]⟩, hpf,
    Finset.prod_pair hpq]
  rfl

/-! ### Regrouping of the main term -/

/-- The main term as a sum over the kernel index and the coprime mollifier index. -/
theorem mainSum_pair {θ R T : ℝ} (hT : 1 ≤ T) (b a : ℕ → ℝ) :
    mainSum θ R T b a = (Real.log T)⁻¹ ^ 2 * ∑ m ∈ Krange R T, a m *
      ∑ k ∈ Krange θ T, (if Nat.Coprime k m then b k * cexp T (k * m) 1 else 0) := by
  unfold mainSum
  congr 1
  set s := (Krange θ T ×ˢ Krange R T).filter (fun x => Nat.Coprime x.1 x.2) with hs
  have hmaps : ∀ x ∈ s, x.1 * x.2 ∈ Krange (θ + R) T := fun x hx =>
    mul_mem_Krange hT (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
  have h1 : ∀ n ∈ Krange (θ + R) T, coefSf θ R T b a n * WPD.ckn T n 1 =
      ∑ x ∈ s.filter (fun x => x.1 * x.2 = n), b x.1 * a x.2 * cexp T (x.1 * x.2) 1 := by
    intro n _
    have hfil : (Krange θ T ×ˢ Krange R T).filter
        (fun x => x.1 * x.2 = n ∧ Nat.Coprime x.1 x.2) = s.filter (fun x => x.1 * x.2 = n) := by
      ext x; simp only [hs, Finset.mem_filter]; tauto
    unfold coefSf
    rw [hfil, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2, ckn_one_right]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_fiberwise_of_maps_to hmaps (fun x => b x.1 * a x.2 * cexp T (x.1 * x.2) 1),
    hs, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : Nat.Coprime k m
  · rw [if_pos h, if_pos h]; ring
  · rw [if_neg h, if_neg h, mul_zero]

/-- Inner sum for a kernel index with at least two primes: only `k = 1` contributes. -/
theorem inner_two {θ T : ℝ} (hT : 1 < T) (hθ : 0 ≤ θ) (b : ℕ → ℝ) {m : ℕ}
    (hc : 2 ≤ m.primeFactors.card) :
    ∑ k ∈ Krange θ T, (if Nat.Coprime k m then b k * cexp T (k * m) 1 else 0) =
      b 1 * cexp T m 1 := by
  rw [Finset.sum_eq_single_of_mem 1 (one_mem_Krange hT hθ)]
  · rw [if_pos (Nat.coprime_one_left m), one_mul]
  · intro k hk hk1
    by_cases hcop : Nat.Coprime k m
    · rw [if_pos hcop]
      by_contra hne
      have hcard := (cexp_support (right_ne_zero_of_mul hne)).2
      have hk0 : 1 ≤ k := BHB.Red.one_le_of_mem_Krange hk
      have e : (k * m).primeFactors.card = k.primeFactors.card + m.primeFactors.card := by
        rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors]
      exact hk1 (eq_one_of_card_zero hk0 (by omega))
    · rw [if_neg hcop]

/-- Inner sum for a prime kernel index: `k = 1` or `k` another prime. -/
theorem inner_prime {θ T : ℝ} (hT : 1 < T) (hθ : 0 ≤ θ) (b : ℕ → ℝ)
    (hbsq : ∀ k, b k ≠ 0 → Squarefree k) {q : ℕ} (hq : q.Prime) :
    ∑ k ∈ Krange θ T, (if Nat.Coprime k q then b k * cexp T (k * q) 1 else 0) =
      b 1 * cexp T q 1 +
        ∑ p ∈ (Krange θ T).filter Nat.Prime, (if p = q then 0 else b p * (c2 p * c2 q)) := by
  have h1mem : 1 ∈ Krange θ T := one_mem_Krange hT hθ
  have hR : ∑ p ∈ (Krange θ T).filter Nat.Prime, (if p = q then 0 else b p * (c2 p * c2 q)) =
      ∑ k ∈ (Krange θ T).erase 1,
        (if k.Prime then (if k = q then 0 else b k * (c2 k * c2 q)) else 0) := by
    rw [Finset.sum_filter]
    exact (Finset.sum_erase _ (by simp [Nat.not_prime_one])).symm
  rw [← Finset.add_sum_erase _ _ h1mem, if_pos (Nat.coprime_one_left q), one_mul, hR]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk1, hkm⟩ := Finset.mem_erase.mp hk
  have hk0 : 1 ≤ k := BHB.Red.one_le_of_mem_Krange hkm
  by_cases hp : k.Prime
  · rw [if_pos hp]
    by_cases hkq : k = q
    · rw [if_pos hkq, if_neg]
      rw [hkq, Nat.coprime_self]
      exact hq.ne_one
    · rw [if_neg hkq, if_pos ((Nat.coprime_primes hp hq).mpr hkq), cexp_two_primes T hp hq hkq]
  · rw [if_neg hp]
    by_cases hcop : Nat.Coprime k q
    · rw [if_pos hcop]
      by_contra hne
      have hb := hbsq k (left_ne_zero_of_mul hne)
      have hcard := (cexp_support (right_ne_zero_of_mul hne)).2
      have e : (k * q).primeFactors.card = k.primeFactors.card + 1 := by
        rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
          hq.primeFactors, Finset.card_singleton]
      rcases Nat.lt_or_ge k.primeFactors.card 1 with h | h
      · exact hk1 (eq_one_of_card_zero hk0 (by omega))
      · exact hp (prime_of_card_one hb (by omega))
    · rw [if_neg hcop]

/-- The main term for a kernel array supported on the primes. -/
theorem mainSum_one {θ R T : ℝ} (hT : 1 < T) (hθ : 0 ≤ θ) (b a : ℕ → ℝ)
    (hbsq : ∀ k, b k ≠ 0 → Squarefree k)
    (ha : ∀ m, a m ≠ 0 → Squarefree m ∧ m.primeFactors.card = 1) :
    mainSum θ R T b a = (Real.log T)⁻¹ ^ 2 *
      (b 1 * ∑ q ∈ (Krange R T).filter Nat.Prime, a q * cexp T q 1 +
        ∑ q ∈ (Krange R T).filter Nat.Prime, a q *
          ∑ p ∈ (Krange θ T).filter Nat.Prime, (if p = q then 0 else b p * (c2 p * c2 q))) := by
  rw [mainSum_pair hT.le]
  congr 1
  have h1 : ∑ m ∈ Krange R T, a m *
        ∑ k ∈ Krange θ T, (if Nat.Coprime k m then b k * cexp T (k * m) 1 else 0) =
      ∑ m ∈ (Krange R T).filter Nat.Prime, a m *
        ∑ k ∈ Krange θ T, (if Nat.Coprime k m then b k * cexp T (k * m) 1 else 0) := by
    symm
    apply Finset.sum_filter_of_ne
    intro m _ hne
    obtain ⟨hsq, hc⟩ := ha m (left_ne_zero_of_mul hne)
    exact prime_of_card_one hsq hc
  rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [inner_prime hT hθ b hbsq (Finset.mem_filter.mp hq).2]
  ring

/-- The main term for a kernel array supported on integers with at least two primes. -/
theorem mainSum_ge_two {θ R T : ℝ} (hT : 1 < T) (hθ : 0 ≤ θ) (b a : ℕ → ℝ)
    (ha : ∀ m, a m ≠ 0 → 2 ≤ m.primeFactors.card) :
    mainSum θ R T b a = (Real.log T)⁻¹ ^ 2 * (b 1 * ∑ m ∈ Krange R T, a m * cexp T m 1) := by
  rw [mainSum_pair hT.le]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h0 : a m = 0
  · rw [h0, zero_mul, zero_mul, mul_zero]
  · rw [inner_two hT hθ b (ha m h0)]
    ring

/-- With at least three primes in every kernel index the main term vanishes. -/
theorem mainSum_ge_three {θ R T : ℝ} (hT : 1 < T) (hθ : 0 ≤ θ) (b a : ℕ → ℝ)
    (ha : ∀ m, a m ≠ 0 → 3 ≤ m.primeFactors.card) : mainSum θ R T b a = 0 := by
  rw [mainSum_ge_two hT hθ b a (fun m hm => by have := ha m hm; omega)]
  have h0 : ∑ m ∈ Krange R T, a m * cexp T m 1 = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases h : a m = 0
    · rw [h, zero_mul]
    · have hc := ha m h
      have : cexp T m 1 = 0 := by
        by_contra hne
        have := (cexp_support hne).2
        omega
      rw [this, mul_zero]
  rw [h0, mul_zero, mul_zero]

/-! ### The mollifier array -/

/-- Mollifier coefficients of taper power `n + 1` and length `θ`; zero outside `k ≤ T^θ`. -/
def molB (n : ℕ) (θ T : ℝ) (k : ℕ) : ℝ := WPD.molCoef (Polynomial.X ^ (n + 1)) θ T k

theorem molB_one (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (T : ℝ) : molB n θ T 1 = 1 := by
  unfold molB WPD.molCoef Ptilde un
  simp [hθ]

theorem molB_prime (n : ℕ) (θ T : ℝ) {p : ℕ} (hp : p.Prime) :
    molB n θ T p = -Ptilde (Polynomial.X ^ (n + 1)) θ (un T p) := by
  unfold molB WPD.molCoef
  rw [ArithmeticFunction.moebius_apply_prime hp]
  push_cast
  ring

theorem molB_squarefree {n : ℕ} {θ T : ℝ} {k : ℕ} (h : molB n θ T k ≠ 0) : Squarefree k := by
  apply ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp
  intro h0
  apply h
  unfold molB WPD.molCoef
  rw [h0]
  simp

theorem abs_molB_le (n : ℕ) {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange θ T) :
    |molB n θ T k| ≤ 1 - un T k / θ := by
  have h0 : 0 ≤ un T k := un_nonneg' hT k
  have hle : un T k ≤ θ := un_le_of_mem hT hk
  have hx0 : 0 ≤ 1 - un T k / θ := by
    have : un T k / θ ≤ 1 := (div_le_one hθ).mpr hle
    linarith
  have hx1 : 1 - un T k / θ ≤ 1 := by
    have : 0 ≤ un T k / θ := div_nonneg h0 hθ.le
    linarith
  have hμ : |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  unfold molB WPD.molCoef Ptilde
  rw [if_pos ⟨h0, hle⟩, Polynomial.eval_pow, Polynomial.eval_X, abs_mul,
    abs_of_nonneg (pow_nonneg hx0 _)]
  calc |((ArithmeticFunction.moebius k : ℤ) : ℝ)| * (1 - un T k / θ) ^ (n + 1)
      ≤ 1 * (1 - un T k / θ) ^ (n + 1) := mul_le_mul_of_nonneg_right hμ (pow_nonneg hx0 _)
    _ = (1 - un T k / θ) ^ (n + 1) := one_mul _
    _ ≤ 1 - un T k / θ := pow_le_of_le_one hx0 hx1 (Nat.succ_ne_zero n)

theorem abs_molB_le_one (n : ℕ) {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) {k : ℕ}
    (hk : k ∈ Krange θ T) : |molB n θ T k| ≤ 1 := by
  have h := abs_molB_le n hθ hT hk
  have : 0 ≤ un T k / θ := div_nonneg (un_nonneg' hT k) hθ.le
  linarith

/-- On `k ≤ T^θ` the mollifier array is the coefficient array of the physical detector. -/
theorem bcoefP_eq_molB (n : ℕ) {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange θ T) :
    LowBand.bcoefP (fun x => Polynomial.eval x (Polynomial.X ^ (n + 1))) θ T k = molB n θ T k := by
  have hk1 := BHB.Red.one_le_of_mem_Krange hk
  unfold LowBand.bcoefP molB WPD.molCoef Ptilde
  rw [if_pos ⟨un_nonneg' hT k, un_le_of_mem hT hk⟩]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  rw [taper_eq hθ hT hk1]

/-! ### The kernel array -/

theorem big_prime (Y : ℝ) (a : ℕ → ℝ) {q : ℕ} (hq : q.Prime) :
    bigCoef Y a q = (if Y ≤ (q:ℝ) then 1 else 0) * a q := by
  unfold bigCoef
  rw [hq.primeFactors]
  by_cases h : Y ≤ (q:ℝ)
  · rw [if_pos (by simpa using h), if_pos h, one_mul]
  · rw [if_neg (by simpa using h), if_neg h, zero_mul]

theorem kern_one_prime (K : (Fin 1 → ℝ) → ℝ) (T : ℝ) {q : ℕ} (hq : q.Prime) :
    WPD.kernCoef 1 K T q = un T q * K (fun _ => un T q) := by
  have h := WPD.DeltaAux.kernCoef_tuple K T (p := fun _ : Fin 1 => q) (Subsingleton.strictMono _)
    (fun _ => hq)
  simpa using h

theorem big_pair (Y : ℝ) (a : ℕ → ℝ) {w : Fin 2 → ℕ} (hpr : ∀ i, (w i).Prime) :
    bigCoef Y a (w 0 * w 1) =
      (if Y ≤ (w 0 : ℝ) ∧ Y ≤ (w 1 : ℝ) then 1 else 0) * a (w 0 * w 1) := by
  unfold bigCoef
  rw [Nat.primeFactors_mul (hpr 0).ne_zero (hpr 1).ne_zero, (hpr 0).primeFactors,
    (hpr 1).primeFactors]
  by_cases h : Y ≤ (w 0 : ℝ) ∧ Y ≤ (w 1 : ℝ)
  · rw [if_pos (by simpa [or_imp, forall_and] using h), if_pos h, one_mul]
  · rw [if_neg (by simpa [or_imp, forall_and] using h), if_neg h, zero_mul]

theorem kern_two_pair (K : (Fin 2 → ℝ) → ℝ) (hKs : FnSymm K) (T : ℝ) {w : Fin 2 → ℕ}
    (hinj : Function.Injective w) (hpr : ∀ i, (w i).Prime) :
    WPD.kernCoef 2 K T (w 0 * w 1) = un T (w 0) * un T (w 1) * K (fun i => un T (w i)) := by
  have h := kernCoef_tuple K hKs T hinj hpr
  rwa [Fin.prod_univ_two, Fin.prod_univ_two] at h

/-! ### The integral of the taper -/

theorem integral_taper (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∫ x in Set.Ici (0 : Fin 1 → ℝ), ind (x 0) * (-Pc (Polynomial.X ^ (n + 1)) θ (x 0)) =
      -(θ / ((n:ℝ) + 2)) := by
  have hP : Polynomial.eval 0 (Polynomial.X ^ (n + 1) : Polynomial ℝ) = 0 := by simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have hneg : x 0 < 0 := by
      by_contra h
      apply hx
      rw [Set.mem_Ici, Pi.le_def]
      intro i
      rw [Fin.eq_zero i]
      exact not_lt.mp h
    rw [ind_of_neg hneg, zero_mul])]
  rw [integral_fin1 (fun x : Fin 1 → ℝ => ind (x 0) * (-Pc (Polynomial.X ^ (n + 1)) θ (x 0)))]
  have e1 : (fun t : ℝ => ind t * (-Pc (Polynomial.X ^ (n + 1)) θ t)) =
      fun t => -(ind t * Pc (Polynomial.X ^ (n + 1)) θ t) := by funext t; ring
  rw [e1, integral_neg, integral_ind_mul hθ.le (fun t ht => Pc_eq_zero hP hθ ht.le)]
  congr 1
  have e2 : ∀ t ∈ Set.uIcc 0 θ, Pc (Polynomial.X ^ (n + 1)) θ t =
      (θ⁻¹) ^ (n + 1) * ((θ - t) ^ (n + 1) * t ^ 0) := by
    intro t ht
    rw [Set.uIcc_of_le hθ.le] at ht
    unfold Pc
    rw [max_eq_left ht.1, min_eq_left ht.2, Polynomial.eval_pow, Polynomial.eval_X, pow_zero,
      mul_one, ← mul_pow]
    congr 1
    field_simp
  rw [intervalIntegral.integral_congr e2, intervalIntegral.integral_const_mul,
    FortyBoxMixedMoments.beta_integral 0 (n + 1) θ]
  have hfac : ((n + 1 + 1).factorial : ℝ) = ((n:ℝ) + 2) * ((n + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ (n + 1)]
    push_cast
    ring
  have hf0 : ((n + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hn2 : ((n:ℝ) + 2) ≠ 0 := by positivity
  rw [show 0 + (n + 1) + 1 = n + 1 + 1 by omega, hfac, pow_succ θ (n + 1), inv_pow]
  simp only [Nat.factorial_zero, one_mul]
  have hθn : θ ^ (n + 1) ≠ 0 := pow_ne_zero _ hθ.ne'
  field_simp

#print axioms mainSum_one
#print axioms mainSum_ge_three
#print axioms integral_taper
end Frontier580
end
