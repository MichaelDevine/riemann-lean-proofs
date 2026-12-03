/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The collision part of (mollifier) x (kernel polynomial) has mean square zero against
   `ζ′ / log T` over the zeros, under RH, when the kernel primes are at least `T^δ(T)` and
   `T^{-δ(T)}` beats every power of `1 + log T`. The second-moment statement for small coefficient
   families is `small_family_sq_zero` (module `ShortSecondMomentBound`, written by Carbon at C1's
   request and recompiled here); this file supplies its hypothesis: the divisor-weighted sums of
   the collision coefficients, for every weight `dtau s`. Also the cut exponent
   `cutExp2 T = (log (1 + log T))² / log T` and its three limits. -/
import ShortTripleLetters
import ShortSecondMomentBound
noncomputable section
open MeasureTheory Filter Topology Distinct67 BHB
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

open BHB.Arith in
/-- The harmonic `dtau s` sum over the multiples of a prime. -/
theorem sum_dvd_dtau_le_gen (s : ℕ) {p N : ℕ} (hp : p.Prime) :
    ∑ k ∈ (Finset.Icc 1 N).filter (fun k => p ∣ k), dtau s k / (k:ℝ) ≤
      (s:ℝ) / (p:ℝ) * (1 + Real.log N) ^ s := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  set S := (Finset.Icc 1 N).filter (fun k => p ∣ k) with hS
  have hinj : ∀ x ∈ S, ∀ y ∈ S, x / p = y / p → x = y := by
    intro x hx y hy h
    have hx' : p ∣ x := (Finset.mem_filter.mp hx).2
    have hy' : p ∣ y := (Finset.mem_filter.mp hy).2
    rw [← Nat.div_mul_cancel hx', ← Nat.div_mul_cancel hy', h]
  have e : ∑ k ∈ S, dtau s k / (k:ℝ) =
      ∑ j ∈ S.image (fun k => k / p), dtau s (p * j) / ((p * j : ℕ) : ℝ) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : p ∣ k := (Finset.mem_filter.mp hk).2
    rw [Nat.mul_div_cancel' hk']
  rw [e]
  calc ∑ j ∈ S.image (fun k => k / p), dtau s (p * j) / ((p * j : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.Icc 1 N, dtau s (p * j) / ((p * j : ℕ) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
          have hk1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
          have hk' : p ∣ k := (Finset.mem_filter.mp hk).2
          rw [Finset.mem_Icc]
          exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hk') hp.pos, (Nat.div_le_self k p).trans hk1.2⟩
        · intro j _ _; exact div_nonneg (dtau_nonneg s _) (Nat.cast_nonneg _)
    _ ≤ ∑ j ∈ Finset.Icc 1 N, (s:ℝ) / (p:ℝ) * (dtau s j / (j:ℝ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have hj0 : (0:ℝ) < j := by linarith
        have hm := dtau_mul_le s p j
        rw [dtau_prime s hp] at hm
        have hpj : (0:ℝ) < ((p * j : ℕ) : ℝ) := by push_cast; positivity
        rw [div_le_iff₀ hpj]
        calc dtau s (p * j) ≤ (s:ℝ) * dtau s j := hm
          _ = (s:ℝ) / (p:ℝ) * (dtau s j / (j:ℝ)) * ((p * j : ℕ) : ℝ) := by push_cast; field_simp
    _ = (s:ℝ) / (p:ℝ) * ∑ j ∈ Finset.Icc 1 N, dtau s j / (j:ℝ) := by rw [Finset.mul_sum]
    _ ≤ (s:ℝ) / (p:ℝ) * (1 + Real.log N) ^ s :=
        mul_le_mul_of_nonneg_left (sum_dtau_div_le s N) (by positivity)

open BHB.Arith in
/-- The harmonic `dtau s` sum over the `k ≤ T^θ` that share a prime with `m`, when every prime of
`m` is at least `T^δ`. -/
theorem sum_notCoprime_le_gen (s : ℕ) {θ T δ : ℝ} (hT : 3 ≤ T) (hθ : θ ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    (hp : ∀ p ∈ m.primeFactors, T ^ δ ≤ (p:ℝ)) :
    ∑ k ∈ Krange θ T, (if ¬ Nat.Coprime k m then dtau s k / (k:ℝ) else 0) ≤
      m.primeFactors.card * ((s:ℝ) * T ^ (-δ) * (1 + Real.log T) ^ s) := by
  have hT0 : (0:ℝ) < T := by linarith
  have hT1 : (1:ℝ) ≤ T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have key : ∀ k ∈ Krange θ T, (if ¬ Nat.Coprime k m then dtau s k / (k:ℝ) else 0) ≤
      ∑ p ∈ m.primeFactors, (if p ∣ k then dtau s k / (k:ℝ) else 0) := by
    intro k _
    have hnn : ∀ p ∈ m.primeFactors, (0:ℝ) ≤ (if p ∣ k then dtau s k / (k:ℝ) else 0) := by
      intro p _
      by_cases h : p ∣ k
      · rw [if_pos h]; exact div_nonneg (dtau_nonneg s k) (Nat.cast_nonneg k)
      · rw [if_neg h]
    by_cases h : Nat.Coprime k m
    · rw [if_neg (not_not.mpr h)]; exact Finset.sum_nonneg hnn
    · rw [if_pos h]
      obtain ⟨p, hpp, hpk, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpm, by omega⟩
      calc dtau s k / (k:ℝ) = (if p ∣ k then dtau s k / (k:ℝ) else 0) := by rw [if_pos hpk]
        _ ≤ _ := Finset.single_le_sum hnn hmem
  calc ∑ k ∈ Krange θ T, (if ¬ Nat.Coprime k m then dtau s k / (k:ℝ) else 0)
      ≤ ∑ k ∈ Krange θ T, ∑ p ∈ m.primeFactors, (if p ∣ k then dtau s k / (k:ℝ) else 0) :=
        Finset.sum_le_sum key
    _ = ∑ p ∈ m.primeFactors, ∑ k ∈ Krange θ T, (if p ∣ k then dtau s k / (k:ℝ) else 0) :=
        Finset.sum_comm
    _ ≤ ∑ p ∈ m.primeFactors, ((s:ℝ) * T ^ (-δ) * (1 + Real.log T) ^ s) := by
        refine Finset.sum_le_sum fun p hpm => ?_
        have hpp := Nat.prime_of_mem_primeFactors hpm
        have hp0 : (0:ℝ) < p := by exact_mod_cast hpp.pos
        rw [← Finset.sum_filter]
        have h1 := sum_dvd_dtau_le_gen s (N := ⌊ymol θ T⌋₊) hpp
        have hTδ : 0 < T ^ δ := Real.rpow_pos_of_pos hT0 δ
        have h2 : (s:ℝ) / (p:ℝ) ≤ (s:ℝ) * T ^ (-δ) := by
          rw [Real.rpow_neg hT0.le, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ hTδ (hp p hpm)) (Nat.cast_nonneg s)
        have h3 : (1 + Real.log (⌊ymol θ T⌋₊ : ℝ)) ^ s ≤ (1 + Real.log T) ^ s :=
          pow_le_pow_left₀ (by have := Real.log_natCast_nonneg ⌊ymol θ T⌋₊; linarith)
            (by linarith [log_floor_le hT1 hθ]) s
        calc _ ≤ (s:ℝ) / (p:ℝ) * (1 + Real.log (⌊ymol θ T⌋₊ : ℝ)) ^ s := h1
          _ ≤ (s:ℝ) * T ^ (-δ) * (1 + Real.log T) ^ s :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = m.primeFactors.card * ((s:ℝ) * T ^ (-δ) * (1 + Real.log T) ^ s) := by
        rw [Finset.sum_const, nsmul_eq_mul]

open BHB.Arith in
/-- The `dtau s`-weighted sum of the collision coefficients has the saving `T^{-δ}` when every
prime of a kernel index is at least `T^δ`. -/
theorem collision_dtau_sum_le (s : ℕ) {θ R T δ : ℝ} (hT : 3 ≤ T) (hθ : θ ≤ 1) (hR : R ≤ 1)
    (r : ℕ) (b a : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A) (hb : ∀ k ∈ Krange θ T, |b k| ≤ 1)
    (ha : ∀ m, |a m| ≤ A)
    (hsupp : ∀ m, a m ≠ 0 → m.primeFactors.card = r ∧ ∀ p ∈ m.primeFactors, T ^ δ ≤ (p:ℝ)) :
    ∑ n ∈ Krange (θ + R) T, |coefCol θ R T b a n| * dtau s n / (n:ℝ) ≤
      (s:ℝ) * A * r * T ^ (-δ) * (1 + Real.log T) ^ (2 * s) := by
  have hT1 : (1:ℝ) ≤ T := by linarith
  have hT0 : (0:ℝ) < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hTd : 0 ≤ T ^ (-δ) := Real.rpow_nonneg hT0.le _
  have c0 : 0 ≤ (s:ℝ) * T ^ (-δ) * (1 + Real.log T) ^ s :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg s) hTd) (by positivity)
  set S := (Krange θ T ×ˢ Krange R T).filter (fun x => ¬ Nat.Coprime x.1 x.2) with hS
  let G : ℕ × ℕ → ℝ := fun x => |a x.2| * (dtau s x.1 / (x.1:ℝ)) * (dtau s x.2 / (x.2:ℝ))
  have step1 : ∀ n ∈ Krange (θ + R) T, |coefCol θ R T b a n| * dtau s n / (n:ℝ) ≤
      ∑ x ∈ S.filter (fun x => x.1 * x.2 = n), G x := by
    intro n hn
    have hn1 : 1 ≤ n := BHB.Red.one_le_of_mem_Krange hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
    have hfil : (Krange θ T ×ˢ Krange R T).filter
        (fun x => x.1 * x.2 = n ∧ ¬ Nat.Coprime x.1 x.2) = S.filter (fun x => x.1 * x.2 = n) := by
      ext x; simp only [hS, Finset.mem_filter]; tauto
    unfold coefCol
    rw [hfil, div_le_iff₀ hn0, Finset.sum_mul]
    calc |∑ x ∈ S.filter (fun x => x.1 * x.2 = n), b x.1 * a x.2| * dtau s n
        ≤ (∑ x ∈ S.filter (fun x => x.1 * x.2 = n), |a x.2|) * dtau s n := by
          apply mul_le_mul_of_nonneg_right _ (dtau_nonneg s n)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
          have hk : x.1 ∈ Krange θ T :=
            (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hb x.1 hk)
      _ = ∑ x ∈ S.filter (fun x => x.1 * x.2 = n), |a x.2| * dtau s n := by rw [Finset.sum_mul]
      _ ≤ ∑ x ∈ S.filter (fun x => x.1 * x.2 = n), G x * (n:ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxn : x.1 * x.2 = n := (Finset.mem_filter.mp hx).2
          have hmem := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          have hx1 : (0:ℝ) < x.1 := by exact_mod_cast BHB.Red.one_le_of_mem_Krange hmem.1
          have hx2 : (0:ℝ) < x.2 := by exact_mod_cast BHB.Red.one_le_of_mem_Krange hmem.2
          have hd : dtau s n ≤ dtau s x.1 * dtau s x.2 := by
            rw [← hxn]; exact dtau_mul_le s x.1 x.2
          have hncast : (n:ℝ) = (x.1:ℝ) * x.2 := by rw [← hxn]; push_cast; ring
          rw [hncast]
          calc |a x.2| * dtau s n ≤ |a x.2| * (dtau s x.1 * dtau s x.2) :=
                mul_le_mul_of_nonneg_left hd (abs_nonneg _)
            _ = G x * ((x.1:ℝ) * x.2) := by simp only [G]; field_simp
  have hmaps : ∀ x ∈ S, x.1 * x.2 ∈ Krange (θ + R) T := fun x hx =>
    mul_mem_Krange hT1 (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
  have step2 : ∑ n ∈ Krange (θ + R) T, ∑ x ∈ S.filter (fun x => x.1 * x.2 = n), G x =
      ∑ x ∈ S, G x := Finset.sum_fiberwise_of_maps_to hmaps G
  have inner : ∀ m ∈ Krange R T, ∑ k ∈ Krange θ T, (if ¬ Nat.Coprime k m then G (k, m) else 0) ≤
      (A * (r * ((s:ℝ) * T ^ (-δ) * (1 + Real.log T) ^ s))) * (dtau s m / (m:ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := BHB.Red.one_le_of_mem_Krange hm
    have hdm : 0 ≤ dtau s m / (m:ℝ) := div_nonneg (dtau_nonneg s m) (Nat.cast_nonneg m)
    have e : ∀ k, (if ¬ Nat.Coprime k m then G (k, m) else 0) =
        (|a m| * (dtau s m / (m:ℝ))) * (if ¬ Nat.Coprime k m then dtau s k / (k:ℝ) else 0) := by
      intro k
      by_cases h : Nat.Coprime k m
      · rw [if_neg (not_not.mpr h), if_neg (not_not.mpr h), mul_zero]
      · rw [if_pos h, if_pos h]; simp only [G]; ring
    simp_rw [e]
    rw [← Finset.mul_sum]
    have hsum0 : 0 ≤ ∑ k ∈ Krange θ T, (if ¬ Nat.Coprime k m then dtau s k / (k:ℝ) else 0) :=
      Finset.sum_nonneg fun k _ => by
        by_cases h : Nat.Coprime k m
        · rw [if_neg (not_not.mpr h)]
        · rw [if_pos h]; exact div_nonneg (dtau_nonneg s k) (Nat.cast_nonneg k)
    by_cases h0 : a m = 0
    · rw [h0, abs_zero, zero_mul, zero_mul]
      exact mul_nonneg (mul_nonneg hA (mul_nonneg (Nat.cast_nonneg r) c0)) hdm
    · obtain ⟨hc, hp⟩ := hsupp m h0
      have h1 := sum_notCoprime_le_gen s hT hθ hm1 hp
      rw [hc] at h1
      calc |a m| * (dtau s m / (m:ℝ)) *
            ∑ k ∈ Krange θ T, (if ¬ Nat.Coprime k m then dtau s k / (k:ℝ) else 0)
          ≤ A * (dtau s m / (m:ℝ)) * ((r:ℝ) * ((s:ℝ) * T ^ (-δ) * (1 + Real.log T) ^ s)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (ha m) hdm) h1 hsum0 (mul_nonneg hA hdm)
        _ = _ := by ring
  have step3 : ∑ x ∈ S, G x ≤ (s:ℝ) * A * r * T ^ (-δ) * (1 + Real.log T) ^ (2 * s) := by
    rw [hS, Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
    calc ∑ m ∈ Krange R T, ∑ k ∈ Krange θ T, (if ¬ Nat.Coprime k m then G (k, m) else 0)
        ≤ ∑ m ∈ Krange R T, (A * (r * ((s:ℝ) * T ^ (-δ) * (1 + Real.log T) ^ s))) *
            (dtau s m / (m:ℝ)) := Finset.sum_le_sum inner
      _ = (A * (r * ((s:ℝ) * T ^ (-δ) * (1 + Real.log T) ^ s))) *
            ∑ m ∈ Krange R T, dtau s m / (m:ℝ) := by rw [Finset.mul_sum]
      _ ≤ (A * (r * ((s:ℝ) * T ^ (-δ) * (1 + Real.log T) ^ s))) * (1 + Real.log T) ^ s := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (mul_nonneg (Nat.cast_nonneg r) c0))
          calc ∑ m ∈ Krange R T, dtau s m / (m:ℝ)
              ≤ (1 + Real.log (⌊ymol R T⌋₊ : ℝ)) ^ s := sum_dtau_div_le s _
            _ ≤ (1 + Real.log T) ^ s :=
              pow_le_pow_left₀ (by have := Real.log_natCast_nonneg ⌊ymol R T⌋₊; linarith)
                (by linarith [log_floor_le hT1 hR]) s
      _ = (s:ℝ) * A * r * T ^ (-δ) * (1 + Real.log T) ^ (2 * s) := by
          rw [two_mul, pow_add]; ring
  calc ∑ n ∈ Krange (θ + R) T, |coefCol θ R T b a n| * dtau s n / (n:ℝ)
      ≤ ∑ n ∈ Krange (θ + R) T, ∑ x ∈ S.filter (fun x => x.1 * x.2 = n), G x :=
        Finset.sum_le_sum step1
    _ = ∑ x ∈ S, G x := step2
    _ ≤ _ := step3

/-- The collision part of the product has mean square zero against `ζ′ / log T`. -/
theorem collision_sq_zero (rh : RiemannHypothesis) (w : BHB.Weight) {θ R : ℝ} (hθ : 0 < θ)
    (hR : 0 ≤ R) (hθR : θ + R < 1 / 2) (r : ℕ) (b a : ℝ → ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A) (δ : ℝ → ℝ)
    (hδ : ∀ C : ℕ, Tendsto (fun T : ℝ => T ^ (-δ T) * (1 + Real.log T) ^ C) atTop (𝓝 0))
    (hb : ∀ᶠ T : ℝ in atTop, ∀ k ∈ Krange θ T, |b T k| ≤ 1)
    (hsq : ∀ᶠ T : ℝ in atTop, ∀ m, a T m ≠ 0 → Squarefree m)
    (hbd : ∀ᶠ T : ℝ in atTop, ∀ m, |a T m| ≤ A * ∏ p ∈ m.primeFactors, un T p)
    (ha : ∀ᶠ T : ℝ in atTop, ∀ m, |a T m| ≤ A)
    (hsupp : ∀ᶠ T : ℝ in atTop, ∀ m, a T m ≠ 0 →
      m.primeFactors.card = r ∧ ∀ p ∈ m.primeFactors, T ^ δ T ≤ (p:ℝ)) :
    MomentLimit w.toHeightWeight (fun T z => ‖deriv riemannZeta z *
      (∑ n ∈ Krange (θ + R) T, ((coefCol θ R T (b T) (a T) n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) /
        (Real.log T : ℂ)‖ ^ 2) 0 := by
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
  have hs : ∀ C s : ℕ, Tendsto (fun T : ℝ => (1 + Real.log T) ^ C *
      ∑ n ∈ Krange (θ + R) T, |e T n| * BHB.Arith.dtau s n / (n : ℝ)) atTop (𝓝 0) := by
    intro C s
    have hlim : Tendsto (fun T : ℝ => (s:ℝ) * A * r / M *
        (T ^ (-δ T) * (1 + Real.log T) ^ (C + 2 * s))) atTop (𝓝 0) := by
      simpa using (hδ (C + 2 * s)).const_mul ((s:ℝ) * A * r / M)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
      have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ =>
        div_nonneg (mul_nonneg (abs_nonneg _) (BHB.Arith.dtau_nonneg s n)) (Nat.cast_nonneg n))
    · filter_upwards [hb, ha, hsupp, eventually_ge_atTop (3:ℝ)] with T hbT haT hsT hT
      have hL0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      have h1 := collision_dtau_sum_le s (θ := θ) (R := R) (δ := δ T) hT (by linarith)
        (by linarith) r (b T) (a T) hA hbT haT hsT
      have e2 : ∑ n ∈ Krange (θ + R) T, |e T n| * BHB.Arith.dtau s n / (n:ℝ) =
          (∑ n ∈ Krange (θ + R) T,
            |coefCol θ R T (b T) (a T) n| * BHB.Arith.dtau s n / (n:ℝ)) / M := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun n _ => ?_
        change |coefCol θ R T (b T) (a T) n / M| * BHB.Arith.dtau s n / (n:ℝ) = _
        rw [abs_div, abs_of_pos hM0]; ring
      rw [e2]
      calc (1 + Real.log T) ^ C * ((∑ n ∈ Krange (θ + R) T,
            |coefCol θ R T (b T) (a T) n| * BHB.Arith.dtau s n / (n:ℝ)) / M)
          ≤ (1 + Real.log T) ^ C *
              (((s:ℝ) * A * r * T ^ (-δ T) * (1 + Real.log T) ^ (2 * s)) / M) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hM0.le) (by positivity)
        _ = (s:ℝ) * A * r / M * (T ^ (-δ T) * (1 + Real.log T) ^ (C + 2 * s)) := by
            rw [pow_add]; field_simp
  have h0 := small_family_sq_zero rh w (by linarith : 0 < θ + R) hθR e hbound hs
  have h1 := h0.const_mul (M ^ 2)
  rw [mul_zero] at h1
  refine MomentLimit.congr (fun T z => ?_) h1
  have hMc : (M:ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have es : (∑ n ∈ Krange (θ + R) T, ((e T n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) =
      (∑ n ∈ Krange (θ + R) T, ((coefCol θ R T (b T) (a T) n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) / (M:ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    change ((coefCol θ R T (b T) (a T) n / M : ℝ) : ℂ) * (n : ℂ) ^ (-z) = _
    push_cast; ring
  rw [es]
  have e3 : deriv riemannZeta z *
      ((∑ n ∈ Krange (θ + R) T, ((coefCol θ R T (b T) (a T) n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) / (M:ℂ)) /
        (Real.log T : ℂ) =
      (deriv riemannZeta z *
        (∑ n ∈ Krange (θ + R) T, ((coefCol θ R T (b T) (a T) n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) /
          (Real.log T : ℂ)) / (M:ℂ) := by
    field_simp
  rw [e3, norm_div, Complex.norm_real, Real.norm_of_nonneg hM0.le, div_pow]
  field_simp

/-! ### The cut exponent with a saving beyond every power of the logarithm -/

/-- Exponent of the small-prime cut for the mean-square arguments:
the cut is at `T^δ(T) = exp((log (1 + log T))²)`. -/
def cutExp2 (T : ℝ) : ℝ := Real.log (1 + Real.log T) ^ 2 / Real.log T

theorem tendsto_loglog : Tendsto (fun T : ℝ => Real.log (1 + Real.log T)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_one_add_log

theorem cutExp2_saving (C : ℕ) :
    Tendsto (fun T : ℝ => T ^ (-cutExp2 T) * (1 + Real.log T) ^ C) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x * (x - C)) atTop atTop :=
    Filter.Tendsto.atTop_mul_atTop₀ tendsto_id (tendsto_atTop_add_const_right _ (-(C:ℝ)) tendsto_id)
  have h2 : Tendsto (fun x : ℝ => Real.exp (-(x * (x - C)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
  have h3 := h2.comp tendsto_loglog
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hT0 : (0:ℝ) < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos hT
  have h1' : (0:ℝ) < 1 + Real.log T := by linarith
  simp only [Function.comp_apply]
  have e1 : T ^ (-cutExp2 T) = Real.exp (-(Real.log (1 + Real.log T) ^ 2)) := by
    rw [Real.rpow_def_of_pos hT0, cutExp2]
    congr 1
    field_simp
  have e2 : (1 + Real.log T) ^ C = Real.exp ((C:ℝ) * Real.log (1 + Real.log T)) := by
    rw [Real.exp_nat_mul, Real.exp_log h1']
  rw [e1, e2, ← Real.exp_add]
  congr 1
  ring

theorem cutExp2_zero : Tendsto cutExp2 atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  have h2 := h1.comp tendsto_one_add_log
  have h3 := h2.mul tendsto_ratio
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hL : 0 < Real.log T := Real.log_pos hT
  have h1' : (0:ℝ) < 1 + Real.log T := by linarith
  simp only [Function.comp_apply, cutExp2]
  field_simp

theorem cutExp2_sq : Tendsto (fun T : ℝ => cutExp2 T ^ 2 * (1 + Real.log T)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 4 / x) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 4)).tendsto_div_nhds_zero
  have h2 := h1.comp tendsto_one_add_log
  have h3 := h2.mul (tendsto_ratio.pow 2)
  rw [one_pow, zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  have hL : 0 < Real.log T := Real.log_pos hT
  have h1' : (0:ℝ) < 1 + Real.log T := by linarith
  simp only [Function.comp_apply, cutExp2]
  field_simp

#print axioms collision_dtau_sum_le
#print axioms collision_sq_zero
#print axioms cutExp2_saving
#print axioms cutExp2_sq
end Frontier580
end
