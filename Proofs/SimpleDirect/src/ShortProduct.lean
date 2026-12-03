/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The Dirichlet product of a mollifier polynomial `∑_{k ≤ T^θ} b_k k^{-s}` with a polynomial
   `∑_{m ≤ T^R} a_m m^{-s}`, regrouped by `n = k m` and split by the coprimality of `(k, m)`.
   For a mollifier supported on squarefree `k` and a kernel polynomial supported on squarefree
   `m`, the coprime pairs are exactly the squarefree `n` (`coefSf`), and the other pairs are the
   collisions, where a prime of `m` divides `k` (`coefCol`). Elementary bounds:
   the sum of `|a|` over the divisors of `n` is bounded when `|a_m| ≤ A ∏_{p | m} log p / log T`;
   the collision array has a small weighted sum when the primes of `m` are at least `T^δ`. -/
import ShortMainBound
noncomputable section
open MeasureTheory Filter Topology Distinct67 BHB
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

/-- Coefficients of the coprime pairs of the product (the squarefree part). -/
def coefSf (θ R T : ℝ) (b a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ (Krange θ T ×ˢ Krange R T).filter (fun x => x.1 * x.2 = n ∧ Nat.Coprime x.1 x.2),
    b x.1 * a x.2

/-- Coefficients of the pairs with a common prime (the collision part). -/
def coefCol (θ R T : ℝ) (b a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ x ∈ (Krange θ T ×ˢ Krange R T).filter (fun x => x.1 * x.2 = n ∧ ¬ Nat.Coprime x.1 x.2),
    b x.1 * a x.2

theorem mul_mem_Krange {θ R T : ℝ} (hT : 1 ≤ T) {k m : ℕ} (hk : k ∈ Krange θ T)
    (hm : m ∈ Krange R T) : k * m ∈ Krange (θ + R) T := by
  have hT0 : (0:ℝ) < T := by linarith
  have hk1 := BHB.Red.one_le_of_mem_Krange hk
  have hm1 := BHB.Red.one_le_of_mem_Krange hm
  have hkT := BHB.Red.le_of_mem_Krange hT0.le hk
  have hmT := BHB.Red.le_of_mem_Krange hT0.le hm
  rw [Krange, Finset.mem_Icc]
  refine ⟨Nat.mul_pos hk1 hm1, Nat.le_floor ?_⟩
  rw [ymol, Real.rpow_add hT0, Nat.cast_mul]
  exact mul_le_mul hkT hmT (Nat.cast_nonneg m) (Real.rpow_nonneg hT0.le θ)

theorem coef_add (θ R T : ℝ) (b a : ℕ → ℝ) (n : ℕ) :
    coefSf θ R T b a n + coefCol θ R T b a n =
      ∑ x ∈ (Krange θ T ×ˢ Krange R T).filter (fun x => x.1 * x.2 = n), b x.1 * a x.2 := by
  unfold coefSf coefCol
  rw [← Finset.filter_filter, ← Finset.filter_filter]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- The product of the two polynomials is the sum of the squarefree part and the collision part. -/
theorem product_split {θ R T : ℝ} (hT : 1 ≤ T) (b a : ℕ → ℝ) (z : ℂ) :
    (∑ k ∈ Krange θ T, ((b k : ℝ) : ℂ) * (k : ℂ) ^ (-z)) *
      (∑ m ∈ Krange R T, ((a m : ℝ) : ℂ) * (m : ℂ) ^ (-z)) =
    (∑ n ∈ Krange (θ + R) T, ((coefSf θ R T b a n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) +
      ∑ n ∈ Krange (θ + R) T, ((coefCol θ R T b a n : ℝ) : ℂ) * (n : ℂ) ^ (-z) := by
  have hmaps : ∀ x ∈ Krange θ T ×ˢ Krange R T, x.1 * x.2 ∈ Krange (θ + R) T := fun x hx =>
    mul_mem_Krange hT (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hx).2
  rw [Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_add_distrib,
    ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : ∀ x ∈ (Krange θ T ×ˢ Krange R T).filter (fun x => x.1 * x.2 = n),
      ((b x.1 : ℝ) : ℂ) * (x.1 : ℂ) ^ (-z) * (((a x.2 : ℝ) : ℂ) * (x.2 : ℂ) ^ (-z)) =
        ((b x.1 * a x.2 : ℝ) : ℂ) * (n : ℂ) ^ (-z) := by
    intro x hx
    have hn : x.1 * x.2 = n := (Finset.mem_filter.mp hx).2
    rw [← hn, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    push_cast; ring
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← add_mul, ← Complex.ofReal_add, coef_add,
    Complex.ofReal_sum]

/-! ### Sums over the divisors of `n` -/

/-- `∑_{m | n, m squarefree} ∏_{p | m} g p = ∏_{p | n} (1 + g p)`. -/
theorem sum_sqfree_divisors_prod {n : ℕ} (hn : n ≠ 0) (g : ℕ → ℝ) :
    ∑ m ∈ n.divisors with Squarefree m, ∏ p ∈ m.primeFactors, g p =
      ∏ p ∈ n.primeFactors, (1 + g p) := by
  rw [Nat.sum_divisors_filter_squarefree hn, Finset.prod_one_add]
  have e : (UniqueFactorizationMonoid.normalizedFactors n).toFinset = n.primeFactors := by
    rw [Nat.factors_eq]; rfl
  rw [e]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hp : ∀ p ∈ i, Nat.Prime p := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hi hp)
  have hv : i.val.prod = ∏ p ∈ i, p := by rw [Finset.prod_val]; rfl
  rw [hv, Nat.primeFactors_prod hp]

theorem un_nonneg' {T : ℝ} (hT : 1 < T) (n : ℕ) : 0 ≤ un T n :=
  div_nonneg (Real.log_natCast_nonneg n) (Real.log_pos hT).le

theorem sum_un_primeFactors_le {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ n.primeFactors, un T p ≤ un T n := by
  have hL : 0 < Real.log T := Real.log_pos hT
  unfold un
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hL.le
  have hpos : ∀ p ∈ n.primeFactors, ((p : ℕ) : ℝ) ≠ 0 := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos.ne'
  rw [← Real.log_prod hpos, ← Nat.cast_prod]
  have hd : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have h0 : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hd)

/-- The sum of `|a|` over the divisors of `n` is at most `A exp (log n / log T)` when `a` is
supported on squarefree numbers and `|a_m| ≤ A ∏_{p | m} log p / log T`. -/
theorem sum_divisors_abs_le {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hsq : ∀ m, a m ≠ 0 → Squarefree m)
    (hbd : ∀ m, |a m| ≤ A * ∏ p ∈ m.primeFactors, un T p) :
    ∑ m ∈ n.divisors, |a m| ≤ A * Real.exp (un T n) := by
  have h1 : ∑ m ∈ n.divisors, |a m| = ∑ m ∈ n.divisors with Squarefree m, |a m| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with h
    · rfl
    · have : a m = 0 := by
        by_contra h0; exact h (hsq m h0)
      simp [this]
  rw [h1]
  calc ∑ m ∈ n.divisors with Squarefree m, |a m|
      ≤ ∑ m ∈ n.divisors with Squarefree m, A * ∏ p ∈ m.primeFactors, un T p :=
        Finset.sum_le_sum fun m _ => hbd m
    _ = A * ∏ p ∈ n.primeFactors, (1 + un T p) := by
        rw [← Finset.mul_sum, sum_sqfree_divisors_prod (by omega)]
    _ ≤ A * Real.exp (un T n) := by
        apply mul_le_mul_of_nonneg_left _ hA
        calc ∏ p ∈ n.primeFactors, (1 + un T p) ≤ ∏ p ∈ n.primeFactors, Real.exp (un T p) :=
              Finset.prod_le_prod (fun p _ => by have := un_nonneg' hT p; linarith)
                (fun p _ => by linarith [Real.add_one_le_exp (un T p)])
          _ = Real.exp (∑ p ∈ n.primeFactors, un T p) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (un T n) := Real.exp_le_exp.mpr (sum_un_primeFactors_le hT hn)

/-- A sum over the pairs with product `n`, of a nonnegative function of the second factor, is at
most the sum over the divisors of `n`. -/
theorem fiber_sum_le {θ R T : ℝ} {n : ℕ} (hn : n ≠ 0) (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m) :
    ∑ x ∈ (Krange θ T ×ˢ Krange R T).filter (fun x => x.1 * x.2 = n), g x.2 ≤
      ∑ m ∈ n.divisors, g m := by
  set F := (Krange θ T ×ˢ Krange R T).filter (fun x => x.1 * x.2 = n) with hF
  have hinj : ∀ x ∈ F, ∀ y ∈ F, x.2 = y.2 → x = y := by
    intro x hx y hy h
    have hx' : x.1 * x.2 = n := (Finset.mem_filter.mp hx).2
    have hy' : y.1 * y.2 = n := (Finset.mem_filter.mp hy).2
    have hm : 0 < y.2 := by
      rcases Nat.eq_zero_or_pos y.2 with h0 | h0
      · rw [h0, mul_zero] at hy'; exact absurd hy'.symm hn
      · exact h0
    have h1 : x.1 = y.1 := by
      apply Nat.eq_of_mul_eq_mul_right hm
      rw [hy', ← h, hx']
    exact Prod.ext h1 h
  rw [← Finset.sum_image hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    have hx' : x.1 * x.2 = n := (Finset.mem_filter.mp hx).2
    exact Nat.mem_divisors.mpr ⟨⟨x.1, by rw [mul_comm]; exact hx'.symm⟩, hn⟩
  · intro m _ _; exact hg m

/-- Pointwise bound for the collision coefficients (and equally for the squarefree ones). -/
theorem abs_coefCol_le {θ R T : ℝ} (hT : 1 < T) {n : ℕ} (hn : 1 ≤ n) (b a : ℕ → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (hb : ∀ k ∈ Krange θ T, |b k| ≤ 1) (hsq : ∀ m, a m ≠ 0 → Squarefree m)
    (hbd : ∀ m, |a m| ≤ A * ∏ p ∈ m.primeFactors, un T p) :
    |coefCol θ R T b a n| ≤ A * Real.exp (un T n) := by
  unfold coefCol
  calc |∑ x ∈ (Krange θ T ×ˢ Krange R T).filter (fun x => x.1 * x.2 = n ∧ ¬ Nat.Coprime x.1 x.2),
          b x.1 * a x.2|
      ≤ ∑ x ∈ (Krange θ T ×ˢ Krange R T).filter (fun x => x.1 * x.2 = n ∧ ¬ Nat.Coprime x.1 x.2),
          |a x.2| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
        have hk : x.1 ∈ Krange θ T := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hb x.1 hk)
    _ ≤ ∑ x ∈ (Krange θ T ×ˢ Krange R T).filter (fun x => x.1 * x.2 = n), |a x.2| := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.1⟩
        · intro x _ _; exact abs_nonneg _
    _ ≤ ∑ m ∈ n.divisors, |a m| := fiber_sum_le (by omega) (fun m => |a m|) (fun m => abs_nonneg _)
    _ ≤ A * Real.exp (un T n) := sum_divisors_abs_le hT hn a hA hsq hbd

/-! ### The collision sum -/

open BHB.Arith in
theorem dtau_prime (s : ℕ) {p : ℕ} (hp : p.Prime) : dtau s p = s := by
  induction s with
  | zero => simp [dtau, hp.ne_one]
  | succ s ih =>
    rw [dtau_succ, Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne, dtau_one_right, ih]
    push_cast; ring

open BHB.Arith in
theorem divW_le_dtau {K : ℕ} (hK : 1 ≤ K) : divW K ≤ dtau 4 K := by
  unfold divW
  calc ∑ q ∈ K.divisors, |(ArithmeticFunction.moebius q : ℝ)| * (q:ℝ) / (Nat.totient q : ℝ)
      ≤ ∑ q ∈ K.divisors, dtau 2 K := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := Nat.pos_of_mem_divisors hq
        have hqK : q ∣ K := (Nat.mem_divisors.mp hq).1
        have hμ : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
          have := ArithmeticFunction.abs_moebius_le_one (n := q)
          exact_mod_cast this
        have h1 := div_totient_le hq1
        have h2 := dtau_dvd_le (s := 2) (by norm_num) hqK (by omega : K ≠ 0)
        have hφ : (0:ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        have hq0 : (0:ℝ) ≤ (q:ℝ) / (Nat.totient q : ℝ) := by positivity
        calc |(ArithmeticFunction.moebius q : ℝ)| * (q:ℝ) / (Nat.totient q : ℝ)
            = |(ArithmeticFunction.moebius q : ℝ)| * ((q:ℝ) / (Nat.totient q : ℝ)) := by ring
          _ ≤ 1 * ((q:ℝ) / (Nat.totient q : ℝ)) := mul_le_mul_of_nonneg_right hμ hq0
          _ ≤ dtau 2 K := by rw [one_mul]; exact h1.trans h2
    _ = dtau 2 K * dtau 2 K := by
        rw [Finset.sum_const, nsmul_eq_mul, dtau_two]
    _ ≤ dtau 4 K := dtau_mul_dtau_le 2 2 K

open BHB.Arith in
/-- The harmonic `dtau 4` sum over the multiples of a prime. -/
theorem sum_dvd_dtau_le {p N : ℕ} (hp : p.Prime) :
    ∑ k ∈ (Finset.Icc 1 N).filter (fun k => p ∣ k), dtau 4 k / (k:ℝ) ≤
      4 / (p:ℝ) * (1 + Real.log N) ^ 4 := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  set S := (Finset.Icc 1 N).filter (fun k => p ∣ k) with hS
  have hinj : ∀ x ∈ S, ∀ y ∈ S, x / p = y / p → x = y := by
    intro x hx y hy h
    have hx' : p ∣ x := (Finset.mem_filter.mp hx).2
    have hy' : p ∣ y := (Finset.mem_filter.mp hy).2
    rw [← Nat.div_mul_cancel hx', ← Nat.div_mul_cancel hy', h]
  have e : ∑ k ∈ S, dtau 4 k / (k:ℝ) =
      ∑ j ∈ S.image (fun k => k / p), dtau 4 (p * j) / ((p * j : ℕ) : ℝ) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : p ∣ k := (Finset.mem_filter.mp hk).2
    rw [Nat.mul_div_cancel' hk']
  rw [e]
  calc ∑ j ∈ S.image (fun k => k / p), dtau 4 (p * j) / ((p * j : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.Icc 1 N, dtau 4 (p * j) / ((p * j : ℕ) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
          have hk1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
          have hk' : p ∣ k := (Finset.mem_filter.mp hk).2
          rw [Finset.mem_Icc]
          exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hk') hp.pos, (Nat.div_le_self k p).trans hk1.2⟩
        · intro j _ _; exact div_nonneg (dtau_nonneg 4 _) (Nat.cast_nonneg _)
    _ ≤ ∑ j ∈ Finset.Icc 1 N, 4 / (p:ℝ) * (dtau 4 j / (j:ℝ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have hj0 : (0:ℝ) < j := by linarith
        have hm := dtau_mul_le 4 p j
        rw [dtau_prime 4 hp] at hm
        have hpj : (0:ℝ) < ((p * j : ℕ) : ℝ) := by push_cast; positivity
        rw [div_le_iff₀ hpj]
        calc dtau 4 (p * j) ≤ ((4:ℕ):ℝ) * dtau 4 j := hm
          _ = 4 / (p:ℝ) * (dtau 4 j / (j:ℝ)) * ((p * j : ℕ) : ℝ) := by push_cast; field_simp
    _ = 4 / (p:ℝ) * ∑ j ∈ Finset.Icc 1 N, dtau 4 j / (j:ℝ) := by rw [Finset.mul_sum]
    _ ≤ 4 / (p:ℝ) * (1 + Real.log N) ^ 4 :=
        mul_le_mul_of_nonneg_left (sum_dtau_div_le 4 N) (by positivity)

theorem log_floor_le {θ T : ℝ} (hT : 1 ≤ T) (hθ : θ ≤ 1) :
    Real.log (⌊ymol θ T⌋₊ : ℝ) ≤ Real.log T := by
  have hT0 : (0:ℝ) < T := by linarith
  rcases Nat.eq_zero_or_pos ⌊ymol θ T⌋₊ with h0 | h0
  · rw [h0]; simpa using Real.log_nonneg hT
  · apply Real.log_le_log (by exact_mod_cast h0)
    have h1 : (⌊ymol θ T⌋₊ : ℝ) ≤ T ^ θ := Nat.floor_le (Real.rpow_nonneg hT0.le θ)
    have h2 : T ^ θ ≤ T ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hT hθ
    rw [Real.rpow_one] at h2
    exact h1.trans h2

open BHB.Arith in
/-- The harmonic `dtau 4` sum over the `k ≤ T^θ` that share a prime with `m`, when every prime of
`m` is at least `T^δ`. -/
theorem sum_notCoprime_le {θ T δ : ℝ} (hT : 3 ≤ T) (hθ : θ ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    (hp : ∀ p ∈ m.primeFactors, T ^ δ ≤ (p:ℝ)) :
    ∑ k ∈ Krange θ T, (if ¬ Nat.Coprime k m then dtau 4 k / (k:ℝ) else 0) ≤
      m.primeFactors.card * (4 * T ^ (-δ) * (1 + Real.log T) ^ 4) := by
  have hT0 : (0:ℝ) < T := by linarith
  have hT1 : (1:ℝ) ≤ T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have key : ∀ k ∈ Krange θ T, (if ¬ Nat.Coprime k m then dtau 4 k / (k:ℝ) else 0) ≤
      ∑ p ∈ m.primeFactors, (if p ∣ k then dtau 4 k / (k:ℝ) else 0) := by
    intro k _
    have hnn : ∀ p ∈ m.primeFactors, (0:ℝ) ≤ (if p ∣ k then dtau 4 k / (k:ℝ) else 0) := by
      intro p _
      split_ifs
      · exact div_nonneg (dtau_nonneg 4 k) (Nat.cast_nonneg k)
      · exact le_rfl
    by_cases h : Nat.Coprime k m
    · rw [if_neg (not_not.mpr h)]; exact Finset.sum_nonneg hnn
    · rw [if_pos h]
      obtain ⟨p, hpp, hpk, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpm, by omega⟩
      calc dtau 4 k / (k:ℝ) = (if p ∣ k then dtau 4 k / (k:ℝ) else 0) := by rw [if_pos hpk]
        _ ≤ _ := Finset.single_le_sum hnn hmem
  calc ∑ k ∈ Krange θ T, (if ¬ Nat.Coprime k m then dtau 4 k / (k:ℝ) else 0)
      ≤ ∑ k ∈ Krange θ T, ∑ p ∈ m.primeFactors, (if p ∣ k then dtau 4 k / (k:ℝ) else 0) :=
        Finset.sum_le_sum key
    _ = ∑ p ∈ m.primeFactors, ∑ k ∈ Krange θ T, (if p ∣ k then dtau 4 k / (k:ℝ) else 0) :=
        Finset.sum_comm
    _ ≤ ∑ p ∈ m.primeFactors, (4 * T ^ (-δ) * (1 + Real.log T) ^ 4) := by
        refine Finset.sum_le_sum fun p hpm => ?_
        have hpp := Nat.prime_of_mem_primeFactors hpm
        have hp0 : (0:ℝ) < p := by exact_mod_cast hpp.pos
        rw [← Finset.sum_filter]
        have h1 := sum_dvd_dtau_le (N := ⌊ymol θ T⌋₊) hpp
        have hTδ : 0 < T ^ δ := Real.rpow_pos_of_pos hT0 δ
        have h2 : 4 / (p:ℝ) ≤ 4 * T ^ (-δ) := by
          rw [Real.rpow_neg hT0.le, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hTδ (hp p hpm)) (by norm_num)
        have hlogN : 0 ≤ Real.log (⌊ymol θ T⌋₊ : ℝ) := Real.log_natCast_nonneg _
        have h3 : (1 + Real.log (⌊ymol θ T⌋₊ : ℝ)) ^ 4 ≤ (1 + Real.log T) ^ 4 :=
          pow_le_pow_left₀ (by linarith) (by linarith [log_floor_le hT1 hθ]) 4
        calc _ ≤ 4 / (p:ℝ) * (1 + Real.log (⌊ymol θ T⌋₊ : ℝ)) ^ 4 := h1
          _ ≤ 4 * T ^ (-δ) * (1 + Real.log T) ^ 4 :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = m.primeFactors.card * (4 * T ^ (-δ) * (1 + Real.log T) ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]

open BHB.Arith in
/-- The weighted sum of the collision coefficients has a power saving when every prime of a kernel
index is at least `T^δ`. -/
theorem collision_sum_le {θ R T δ : ℝ} (hT : 3 ≤ T) (hθ : θ ≤ 1) (hR : R ≤ 1) (r : ℕ)
    (b a : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A) (hb : ∀ k ∈ Krange θ T, |b k| ≤ 1) (ha : ∀ m, |a m| ≤ A)
    (hsupp : ∀ m, a m ≠ 0 → m.primeFactors.card = r ∧ ∀ p ∈ m.primeFactors, T ^ δ ≤ (p:ℝ)) :
    ∑ n ∈ Krange (θ + R) T, |coefCol θ R T b a n| / (n:ℝ) * divW n ≤
      4 * A * r * T ^ (-δ) * (1 + Real.log T) ^ 8 := by
  have hT1 : (1:ℝ) ≤ T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hTd : 0 ≤ T ^ (-δ) := Real.rpow_nonneg hT0.le _
  have c0 : 0 ≤ 4 * T ^ (-δ) * (1 + Real.log T) ^ 4 :=
    mul_nonneg (mul_nonneg (by norm_num) hTd) (by positivity)
  set s := (Krange θ T ×ˢ Krange R T).filter (fun x => ¬ Nat.Coprime x.1 x.2) with hs
  let G : ℕ × ℕ → ℝ := fun x => |a x.2| * (dtau 4 x.1 / (x.1:ℝ)) * (dtau 4 x.2 / (x.2:ℝ))
  have hG0 : ∀ x, 0 ≤ G x := fun x =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (div_nonneg (dtau_nonneg 4 _) (Nat.cast_nonneg _)))
      (div_nonneg (dtau_nonneg 4 _) (Nat.cast_nonneg _))
  have step1 : ∀ n ∈ Krange (θ + R) T, |coefCol θ R T b a n| / (n:ℝ) * divW n ≤
      ∑ x ∈ s.filter (fun x => x.1 * x.2 = n), G x := by
    intro n hn
    have hn1 : 1 ≤ n := BHB.Red.one_le_of_mem_Krange hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have hfil : (Krange θ T ×ˢ Krange R T).filter
        (fun x => x.1 * x.2 = n ∧ ¬ Nat.Coprime x.1 x.2) = s.filter (fun x => x.1 * x.2 = n) := by
      ext x; simp only [hs, Finset.mem_filter]; tauto
    unfold coefCol
    rw [hfil, div_mul_eq_mul_div, div_le_iff₀ hn0, Finset.sum_mul]
    calc |∑ x ∈ s.filter (fun x => x.1 * x.2 = n), b x.1 * a x.2| * divW n
        ≤ (∑ x ∈ s.filter (fun x => x.1 * x.2 = n), |a x.2|) * dtau 4 n := by
          apply mul_le_mul _ (divW_le_dtau hn1) (divW_nonneg n)
            (Finset.sum_nonneg fun x _ => abs_nonneg _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
          have hk : x.1 ∈ Krange θ T :=
            (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hb x.1 hk)
      _ = ∑ x ∈ s.filter (fun x => x.1 * x.2 = n), |a x.2| * dtau 4 n := by rw [Finset.sum_mul]
      _ ≤ ∑ x ∈ s.filter (fun x => x.1 * x.2 = n), G x * (n:ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxn : x.1 * x.2 = n := (Finset.mem_filter.mp hx).2
          have hmem := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          have hx1 : (0:ℝ) < x.1 := by exact_mod_cast BHB.Red.one_le_of_mem_Krange hmem.1
          have hx2 : (0:ℝ) < x.2 := by exact_mod_cast BHB.Red.one_le_of_mem_Krange hmem.2
          have hd : dtau 4 n ≤ dtau 4 x.1 * dtau 4 x.2 := by
            rw [← hxn]; exact dtau_mul_le 4 x.1 x.2
          have hncast : (n:ℝ) = (x.1:ℝ) * x.2 := by rw [← hxn]; push_cast; ring
          rw [hncast]
          calc |a x.2| * dtau 4 n ≤ |a x.2| * (dtau 4 x.1 * dtau 4 x.2) :=
                mul_le_mul_of_nonneg_left hd (abs_nonneg _)
            _ = G x * ((x.1:ℝ) * x.2) := by simp only [G]; field_simp
  have hmaps : ∀ x ∈ s, x.1 * x.2 ∈ Krange (θ + R) T := fun x hx =>
    mul_mem_Krange hT1 (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
  have step2 : ∑ n ∈ Krange (θ + R) T, ∑ x ∈ s.filter (fun x => x.1 * x.2 = n), G x = ∑ x ∈ s, G x :=
    Finset.sum_fiberwise_of_maps_to hmaps G
  have inner : ∀ m ∈ Krange R T, ∑ k ∈ Krange θ T, (if ¬ Nat.Coprime k m then G (k, m) else 0) ≤
      (A * (r * (4 * T ^ (-δ) * (1 + Real.log T) ^ 4))) * (dtau 4 m / (m:ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := BHB.Red.one_le_of_mem_Krange hm
    have hdm : 0 ≤ dtau 4 m / (m:ℝ) := div_nonneg (dtau_nonneg 4 m) (Nat.cast_nonneg m)
    have e : ∀ k, (if ¬ Nat.Coprime k m then G (k, m) else 0) =
        (|a m| * (dtau 4 m / (m:ℝ))) * (if ¬ Nat.Coprime k m then dtau 4 k / (k:ℝ) else 0) := by
      intro k; simp only [G]; split_ifs <;> ring
    simp_rw [e]
    rw [← Finset.mul_sum]
    have hsum0 : 0 ≤ ∑ k ∈ Krange θ T, (if ¬ Nat.Coprime k m then dtau 4 k / (k:ℝ) else 0) :=
      Finset.sum_nonneg fun k _ => by
        split_ifs
        · exact le_rfl
        · exact div_nonneg (dtau_nonneg 4 k) (Nat.cast_nonneg k)
    by_cases h0 : a m = 0
    · rw [h0, abs_zero, zero_mul, zero_mul]
      exact mul_nonneg (mul_nonneg hA (mul_nonneg (Nat.cast_nonneg r) c0)) hdm
    · obtain ⟨hc, hp⟩ := hsupp m h0
      have h1 := sum_notCoprime_le hT hθ hm1 hp
      rw [hc] at h1
      calc |a m| * (dtau 4 m / (m:ℝ)) *
            ∑ k ∈ Krange θ T, (if ¬ Nat.Coprime k m then dtau 4 k / (k:ℝ) else 0)
          ≤ A * (dtau 4 m / (m:ℝ)) * ((r:ℝ) * (4 * T ^ (-δ) * (1 + Real.log T) ^ 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (ha m) hdm) h1 hsum0 (mul_nonneg hA hdm)
        _ = _ := by ring
  have step3 : ∑ x ∈ s, G x ≤ 4 * A * r * T ^ (-δ) * (1 + Real.log T) ^ 8 := by
    rw [hs, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    calc ∑ m ∈ Krange R T, ∑ k ∈ Krange θ T, (if ¬ Nat.Coprime k m then G (k, m) else 0)
        ≤ ∑ m ∈ Krange R T, (A * (r * (4 * T ^ (-δ) * (1 + Real.log T) ^ 4))) * (dtau 4 m / (m:ℝ)) :=
          Finset.sum_le_sum inner
      _ = (A * (r * (4 * T ^ (-δ) * (1 + Real.log T) ^ 4))) * ∑ m ∈ Krange R T, dtau 4 m / (m:ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (A * (r * (4 * T ^ (-δ) * (1 + Real.log T) ^ 4))) * (1 + Real.log T) ^ 4 := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (mul_nonneg (Nat.cast_nonneg r) c0))
          calc ∑ m ∈ Krange R T, dtau 4 m / (m:ℝ)
              ≤ (1 + Real.log (⌊ymol R T⌋₊ : ℝ)) ^ 4 := sum_dtau_div_le 4 _
            _ ≤ (1 + Real.log T) ^ 4 :=
              pow_le_pow_left₀ (by have := Real.log_natCast_nonneg ⌊ymol R T⌋₊; linarith)
                (by linarith [log_floor_le hT1 hR]) 4
      _ = 4 * A * r * T ^ (-δ) * (1 + Real.log T) ^ 8 := by ring
  calc ∑ n ∈ Krange (θ + R) T, |coefCol θ R T b a n| / (n:ℝ) * divW n
      ≤ ∑ n ∈ Krange (θ + R) T, ∑ x ∈ s.filter (fun x => x.1 * x.2 = n), G x := Finset.sum_le_sum step1
    _ = ∑ x ∈ s, G x := step2
    _ ≤ _ := step3

theorem tendsto_saving {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun T : ℝ => T ^ (-δ) * (1 + Real.log T) ^ 8) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (8:ℝ) hδ).tendsto_div_nhds_zero
  have h2 : Tendsto (fun T : ℝ => 256 * (Real.log T ^ (8:ℝ) / T ^ δ)) atTop (𝓝 0) := by
    have := h.const_mul 256
    rwa [mul_zero] at this
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    have h0 : 0 ≤ Real.log T := Real.log_nonneg hT
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity)
  · filter_upwards [eventually_ge_atTop (3:ℝ)] with T hT
    have hT0 : (0:ℝ) < T := by linarith
    have hL1 : 1 ≤ Real.log T :=
      (Real.le_log_iff_exp_le hT0).mpr ((Real.exp_one_lt_d9.trans (by norm_num)).le.trans hT)
    rw [Real.rpow_neg hT0.le, show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    have hpow : (1 + Real.log T) ^ 8 ≤ 256 * Real.log T ^ 8 := by
      calc (1 + Real.log T) ^ 8 ≤ (2 * Real.log T) ^ 8 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 8
        _ = 256 * Real.log T ^ 8 := by ring
    have hTd : 0 < T ^ δ := Real.rpow_pos_of_pos hT0 δ
    calc (T ^ δ)⁻¹ * (1 + Real.log T) ^ 8 ≤ (T ^ δ)⁻¹ * (256 * Real.log T ^ 8) :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hTd.le)
      _ = 256 * (Real.log T ^ 8 / T ^ δ) := by field_simp

/-- A natural number in `Krange θ T` with `θ ≤ 1` has `log n / log T ≤ 1`. -/
theorem un_le_one_of_mem {θ T : ℝ} (hT : 1 < T) (hθ : θ ≤ 1) {n : ℕ} (hn : n ∈ Krange θ T) :
    un T n ≤ 1 := by
  have hn1 := BHB.Red.one_le_of_mem_Krange hn
  have hL : 0 < Real.log T := Real.log_pos hT
  unfold un
  rw [div_le_one hL]
  have h1 : Real.log (n:ℝ) ≤ Real.log (⌊ymol θ T⌋₊ : ℝ) :=
    Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
  exact h1.trans (log_floor_le hT.le hθ)

/-- The collision part of the product has zero mean against `ζ′ / log T` over the zeros, when the
primes of the kernel indices are at least `T^δ(T)` and `T^{-δ(T)} (1 + log T)^8 → 0`. -/
theorem collision_zero (rh : RiemannHypothesis) (w : BHB.Weight) {θ R : ℝ} (hθ : 0 < θ)
    (hR : 0 ≤ R) (hθR : θ + R < 1 / 2) (r : ℕ) (b a : ℝ → ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A) (δ : ℝ → ℝ)
    (hδ : Tendsto (fun T : ℝ => T ^ (-δ T) * (1 + Real.log T) ^ 8) atTop (𝓝 0))
    (hb : ∀ᶠ T : ℝ in atTop, ∀ k ∈ Krange θ T, |b T k| ≤ 1)
    (hsq : ∀ᶠ T : ℝ in atTop, ∀ m, a T m ≠ 0 → Squarefree m)
    (hbd : ∀ᶠ T : ℝ in atTop, ∀ m, |a T m| ≤ A * ∏ p ∈ m.primeFactors, un T p)
    (ha : ∀ᶠ T : ℝ in atTop, ∀ m, |a T m| ≤ A)
    (hsupp : ∀ᶠ T : ℝ in atTop, ∀ m, a T m ≠ 0 →
      m.primeFactors.card = r ∧ ∀ p ∈ m.primeFactors, T ^ δ T ≤ (p:ℝ)) :
    MomentLimit w.toHeightWeight (fun T z => (deriv riemannZeta z *
      (∑ n ∈ Krange (θ + R) T, ((coefCol θ R T (b T) (a T) n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) /
        (Real.log T : ℂ)).re) 0 := by
  set M : ℝ := A * Real.exp 1 + 1 with hM
  have hM0 : 0 < M := by positivity
  let e : ℝ → ℕ → ℝ := fun T n => coefCol θ R T (b T) (a T) n / M
  have hbound : ∀ᶠ T : ℝ in atTop, ∀ n ∈ Krange (θ + R) T, |e T n| ≤ 1 := by
    filter_upwards [hb, hsq, hbd, eventually_gt_atTop (1:ℝ)] with T hbT hsqT hbdT hT n hn
    have hn1 := BHB.Red.one_le_of_mem_Krange hn
    have h1 := abs_coefCol_le (θ := θ) (R := R) hT hn1 (b T) (a T) hA hbT hsqT hbdT
    have hun : un T n ≤ 1 := un_le_one_of_mem hT (by linarith) hn
    change |coefCol θ R T (b T) (a T) n / M| ≤ 1
    rw [abs_div, abs_of_pos hM0, div_le_one hM0]
    calc |coefCol θ R T (b T) (a T) n| ≤ A * Real.exp (un T n) := h1
      _ ≤ A * Real.exp 1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hun) hA
      _ ≤ M := by rw [hM]; linarith
  have hsum : Tendsto (fun T => ∑ n ∈ Krange (θ + R) T, |e T n| / (n:ℝ) * divW n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T : ℝ => 4 * A * r / M * (T ^ (-δ T) * (1 + Real.log T) ^ 8)) atTop
        (𝓝 0) := by
      simpa using hδ.const_mul (4 * A * r / M)
    refine squeeze_zero' ?_ ?_ hlim
    · exact Eventually.of_forall fun T => Finset.sum_nonneg fun n _ =>
        mul_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg n)) (divW_nonneg n)
    · filter_upwards [hb, ha, hsupp, eventually_ge_atTop (3:ℝ)] with T hbT haT hsT hT
      have h1 := collision_sum_le (θ := θ) (R := R) (δ := δ T) hT (by linarith) (by linarith) r
        (b T) (a T) hA hbT haT hsT
      have e2 : ∑ n ∈ Krange (θ + R) T, |e T n| / (n:ℝ) * divW n =
          (∑ n ∈ Krange (θ + R) T, |coefCol θ R T (b T) (a T) n| / (n:ℝ) * divW n) / M := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun n _ => ?_
        change |coefCol θ R T (b T) (a T) n / M| / (n:ℝ) * divW n = _
        rw [abs_div, abs_of_pos hM0]; ring
      rw [e2, div_le_iff₀ hM0]
      calc ∑ n ∈ Krange (θ + R) T, |coefCol θ R T (b T) (a T) n| / (n:ℝ) * divW n
          ≤ 4 * A * r * T ^ (-δ T) * (1 + Real.log T) ^ 8 := h1
        _ = 4 * A * r / M * (T ^ (-δ T) * (1 + Real.log T) ^ 8) * M := by field_simp
  have h0 := small_family_zero rh w (by linarith : 0 < θ + R) hθR e hbound hsum
  have h1 := h0.const_mul M
  rw [mul_zero] at h1
  refine MomentLimit.congr (fun T z => ?_) h1
  have hMc : (M:ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have es : (∑ n ∈ Krange (θ + R) T, ((e T n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) =
      (∑ n ∈ Krange (θ + R) T, ((coefCol θ R T (b T) (a T) n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) / (M:ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    change ((coefCol θ R T (b T) (a T) n / M : ℝ) : ℂ) * (n : ℂ) ^ (-z) = _
    push_cast; ring
  rw [es, ← Complex.re_ofReal_mul]
  congr 1
  field_simp

#print axioms product_split
#print axioms collision_sum_le
#print axioms tendsto_saving
#print axioms divW_le_dtau
#print axioms sum_notCoprime_le
#print axioms sum_divisors_abs_le
#print axioms abs_coefCol_le
#print axioms collision_zero
end Frontier580
end
