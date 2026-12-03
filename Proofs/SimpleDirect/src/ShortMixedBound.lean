/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The public main term for the triple (mollifier, forward prime polynomial, conjugated prime
   polynomial): `MM T (coefSf b f) a = L⁻² ∑_p (a_p / p) tQ(p)`, and `tQ(p)` differs from a sum
   of products of one-prime sums (`tQ0`) by at most `10 A_v (log T + c₀)`. The difference
   collects the coincidences of two of the primes involved; each coincidence costs one factor
   `log T`. Elementary; no analysis. -/
import ShortMixedIdentity
noncomputable section
open MeasureTheory Filter Topology Distinct67 Distinct67.WPB.MB Distinct67.WPD.MMAux
open BHB (Krange ymol)
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

/-- The contribution of one conjugated prime `p`: the diagonal `q = p` and the forward primes
`q ≠ p`. -/
def tQ (θ R T : ℝ) (b f : ℕ → ℝ) (p : ℕ) : ℝ :=
  f p * innerG θ T b p p +
    ∑ q ∈ (Krange R T).filter Nat.Prime, (if q = p then 0 else f q * innerG θ T b p q)

/-- The same with every coincidence of two primes ignored: products of one-prime sums. -/
def tQ0 (θ R T : ℝ) (b f : ℕ → ℝ) (p : ℕ) : ℝ :=
  f p * (∑ m ∈ Krange θ T, b m * cexp T m 1) +
    ((Real.log p - Real.log T) - Real.log T * b p +
        (∑ t ∈ (Krange θ T).filter Nat.Prime, b t * c2 t) +
        ∑ t ∈ (Krange θ T).filter Nat.Prime, b (p * t) * c2 t) *
      (∑ q ∈ (Krange R T).filter Nat.Prime, f q * c2 q) +
    (1 + b p) * ∑ q ∈ (Krange R T).filter Nat.Prime, f q * c2 q * (Real.log q / 2)

/-- The public main term regrouped by the conjugated prime. -/
theorem MM_triple {θ R h T : ℝ} (hT : 1 < T) (b f a : ℕ → ℝ)
    (hf : ∀ m, f m ≠ 0 → m.Prime ∧ m ∈ Krange R T)
    (ha : ∀ n, a n ≠ 0 → n.Prime ∧ n ∈ Finset.Icc 1 ⌊T ^ h⌋₊) :
    WPD.MM T (coefSf θ R T b f) a = (Real.log T)⁻¹ ^ 2 *
      ∑ p ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime, a p / p * tQ θ R T b f p := by
  rw [MM_eq_sum (Sx := Krange (θ + R) T) (Sa := Finset.Icc 1 ⌊T ^ h⌋₊)
    (fun k hk => by
      by_contra hmem
      exact hk (coefSf_eq_zero_of_not_mem hT.le b f hmem))
    (fun n hn => (ha n hn).2)]
  congr 1
  have hprime : ∑ n ∈ Finset.Icc 1 ⌊T ^ h⌋₊, a n / n *
        ∑ k ∈ Krange (θ + R) T, coefSf θ R T b f k * WPD.ckn T k n =
      ∑ n ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime, a n / n *
        ∑ k ∈ Krange (θ + R) T, coefSf θ R T b f k * WPD.ckn T k n := by
    symm
    apply Finset.sum_filter_of_ne
    intro n _ hne
    have h1 : a n / (n:ℝ) ≠ 0 := left_ne_zero_of_mul hne
    have h2 : a n ≠ 0 := fun h0 => h1 (by rw [h0, zero_div])
    exact (ha n h2).1
  rw [hprime]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [coefSf_sum_pair hT.le b f (fun k => WPD.ckn T k p)]
  have h1 : ∑ m ∈ Krange R T, f m *
      ∑ k ∈ Krange θ T, (if Nat.Coprime k m then b k * WPD.ckn T (k * m) p else 0) =
      ∑ q ∈ (Krange R T).filter Nat.Prime, f q * innerG θ T b p q := by
    symm
    apply Finset.sum_filter_of_ne
    intro m _ hne
    exact (hf m (left_ne_zero_of_mul hne)).1
  rw [h1]
  unfold tQ
  have h2 : ∀ q ∈ (Krange R T).filter Nat.Prime, f q * innerG θ T b p q =
      (if q = p then f q * innerG θ T b p q else 0) +
        (if q = p then 0 else f q * innerG θ T b p q) := by
    intro q _
    by_cases h : q = p
    · rw [if_pos h, if_pos h, add_zero]
    · rw [if_neg h, if_neg h, zero_add]
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib,
    Finset.sum_ite_eq' ((Krange R T).filter Nat.Prime) p (fun q => f q * innerG θ T b p q)]
  congr 1
  by_cases hmem : p ∈ (Krange R T).filter Nat.Prime
  · rw [if_pos hmem]
  · rw [if_neg hmem]
    have hf0 : f p = 0 := by
      by_contra h
      obtain ⟨hp, hpm⟩ := hf p h
      exact hmem (Finset.mem_filter.mpr ⟨hpm, hp⟩)
    rw [hf0, zero_mul]

/-- The part of the mollifier main term with `p` dividing the index. -/
theorem sum_dvd_mollifier {θ T : ℝ} (hT : 1 < T) (hθ : 0 ≤ θ) (b : ℕ → ℝ)
    (hbsq : ∀ k, b k ≠ 0 → Squarefree k) (hbsupp : ∀ k, b k ≠ 0 → k ∈ Krange θ T) {p : ℕ}
    (hp : p.Prime) :
    ∑ m ∈ Krange θ T, (if Nat.Coprime m p then 0 else b m * cexp T m 1) =
      c2 p * (b p * (Real.log p / 2 - Real.log T) +
        ∑ t ∈ (Krange θ T).filter Nat.Prime, b (p * t) * c2 t) := by
  have h1mem := one_mem_Krange hT hθ
  have hre : (∑ m ∈ Krange θ T, (if Nat.Coprime m p then 0 else b m * cexp T m 1)) =
      ∑ m' ∈ Krange θ T, b (p * m') * cexp T (p * m') 1 := by
    symm
    refine Finset.sum_bij_ne_zero (fun m' _ _ => p * m') ?_ ?_ ?_ ?_
    · intro m' _ hne
      exact hbsupp _ (left_ne_zero_of_mul hne)
    · intro m1 _ _ m2 _ _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro m hm hne
      have hnc : ¬ Nat.Coprime m p := by
        intro h
        exact hne (if_pos h)
      have hd : p ∣ m := by
        by_contra h
        exact hnc ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm
      obtain ⟨m', rfl⟩ := hd
      have hm1 := BHB.Red.one_le_of_mem_Krange hm
      have hm'1 : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with h0 | h0
        · rw [h0, mul_zero] at hm1; omega
        · exact h0
      have hm'mem : m' ∈ Krange θ T := by
        rw [Krange, Finset.mem_Icc] at hm ⊢
        exact ⟨hm'1, (Nat.le_mul_of_pos_left m' hp.pos).trans hm.2⟩
      refine ⟨m', hm'mem, ?_, rfl⟩
      rw [if_neg hnc] at hne
      exact hne
    · intro m' _ hne
      have hnc : ¬ Nat.Coprime (p * m') p := by
        intro h
        have h' : Nat.Coprime p p := Nat.Coprime.coprime_mul_right h
        rw [Nat.coprime_self] at h'
        exact hp.ne_one h'
      rw [if_neg hnc]
  rw [hre, sum_one_or_prime (Krange θ T) h1mem]
  · rw [mul_one, cexp_prime T hp, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun t ht => ?_
      have htp := (Finset.mem_filter.mp ht).2
      by_cases h1 : t = p
      · have hb0 : b (p * t) = 0 := by
          by_contra h
          have hs := hbsq _ h
          rw [h1] at hs
          exact hp.ne_one (Nat.isUnit_iff.mp (hs p dvd_rfl))
        rw [hb0, zero_mul, zero_mul, mul_zero]
      · rw [cexp_two_primes T hp htp (Ne.symm h1)]
        ring
  · intro m' hm' hm1 hmp
    by_contra hne
    have hb := hbsq _ (left_ne_zero_of_mul hne)
    have hck := right_ne_zero_of_mul hne
    have hsq' : Squarefree m' := Squarefree.of_mul_right hb
    have hc' : Nat.Coprime m' p := (Nat.squarefree_mul_iff.mp hb).1.symm
    rw [mul_comm p m'] at hck
    rcases one_or_prime_of_cexp (BHB.Red.one_le_of_mem_Krange hm') hsq' hp hc' hck with h | h
    · exact hm1 h
    · exact hmp h

/-- The constant of the Mertens upper bound with the weights `log q / (q - 1)`. -/
def mertC : ℝ := Real.log 4 + 4 + E0

theorem E0_nonneg : 0 ≤ E0 := by
  have h := sum_eps_le 0
  exact (Finset.sum_nonneg fun q _ => abs_nonneg _).trans h

theorem mertC_nonneg : 0 ≤ mertC := by
  have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 := E0_nonneg
  unfold mertC
  linarith

/-- Sum of the weights over the primes up to `T^s`, `s ≤ 1`. -/
theorem sum_c2_le_log {s T : ℝ} (hT : 1 < T) (hs0 : 0 ≤ s) (hs : s ≤ 1) :
    ∑ q ∈ (Krange s T).filter Nat.Prime, c2 q ≤ Real.log T + mertC := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have h := sum_c2_le hT hs0
  have h2 : ∑ q ∈ (Krange s T).filter Nat.Prime, c2 q =
      ∑ q ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter Nat.Prime, |c2 q| :=
    Finset.sum_congr rfl fun q hq => (abs_of_nonneg (c2_nonneg (Finset.mem_filter.mp hq).2)).symm
  rw [h2]
  have h3 : s * Real.log T ≤ Real.log T := by nlinarith
  unfold mertC
  linarith

/-- A sum of terms bounded by the weights. -/
theorem abs_sum_c2_le {s T : ℝ} (hT : 1 < T) (hs0 : 0 ≤ s) (hs : s ≤ 1) (g : ℕ → ℝ)
    (hg : ∀ t, |g t| ≤ 1) :
    |∑ t ∈ (Krange s T).filter Nat.Prime, g t * c2 t| ≤ Real.log T + mertC := by
  refine le_trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_))
    (sum_c2_le_log hT hs0 hs)
  have h0 := c2_nonneg (Finset.mem_filter.mp ht).2
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_left h0 (hg t)

/-- The coincidence error of one conjugated prime. -/
theorem tQ_sub_le {θ R T : ℝ} (hT : 1 < T) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (b f : ℕ → ℝ) {Av : ℝ} (hb1 : b 1 = 1) (hbsq : ∀ k, b k ≠ 0 → Squarefree k)
    (hbsupp : ∀ k, b k ≠ 0 → k ∈ Krange θ T) (hbbd : ∀ k, |b k| ≤ 1)
    (hf : ∀ m, f m ≠ 0 → m.Prime ∧ m ∈ Krange R T) (hfbd : ∀ m, |f m| ≤ Av) {p : ℕ}
    (hp : p.Prime) (hpT : (p:ℝ) ≤ T) :
    |tQ θ R T b f p - tQ0 θ R T b f p| ≤ 10 * Av * (Real.log T + mertC) := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hC0 := mertC_nonneg
  have hAv : 0 ≤ Av := (abs_nonneg _).trans (hfbd 0)
  set Lc : ℝ := Real.log T + mertC with hLc
  have hLLc : Real.log T ≤ Lc := by rw [hLc]; linarith
  have hLc0 : 0 ≤ Lc := by rw [hLc]; linarith
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hlp0 : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg hp1
  have hlpL : Real.log (p:ℝ) ≤ Real.log T := Real.log_le_log (by linarith) hpT
  set Pθ := (Krange θ T).filter Nat.Prime with hPθ
  set PR := (Krange R T).filter Nat.Prime with hPR
  set Sm := ∑ t ∈ Pθ, b t * c2 t with hSm
  set Wp := ∑ t ∈ Pθ, b (p * t) * c2 t with hWp
  set M0 := ∑ m ∈ Krange θ T, b m * cexp T m 1 with hM0
  set B0 := (Real.log p - Real.log T) - Real.log T * b p + Sm + Wp with hB0
  have hSm_le : |Sm| ≤ Lc := abs_sum_c2_le hT hθ0 hθ1 b hbbd
  have hWp_le : |Wp| ≤ Lc := abs_sum_c2_le hT hθ0 hθ1 (fun t => b (p * t)) (fun t => hbbd _)
  have hbp := hbbd p
  have hB0_le : |B0| ≤ 4 * Lc := by
    have h1 : |Real.log p - Real.log T| ≤ Real.log T := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |Real.log T * b p| ≤ Real.log T := by
      rw [abs_mul, abs_of_pos hL]
      exact mul_le_of_le_one_right hL.le hbp
    calc |B0| ≤ |Real.log p - Real.log T| + |Real.log T * b p| + |Sm| + |Wp| := by
          rw [hB0]
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add ((abs_sub _ _).trans (le_refl _)) (le_refl _))) (le_refl _))
      _ ≤ Real.log T + Real.log T + Lc + Lc := by linarith
      _ ≤ 4 * Lc := by linarith
  -- the diagonal
  have hdiag : innerG θ T b p p =
      M0 - c2 p * (b p * (Real.log p / 2 - Real.log T) + Wp) := by
    rw [innerG_diag θ T b hp, ← sum_dvd_mollifier hT hθ0 b hbsq hbsupp hp, hM0,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : Nat.Coprime m p
    · rw [if_pos h, if_pos h, sub_zero]
    · rw [if_neg h, if_neg h, sub_self]
  have hN_le : |c2 p * (b p * (Real.log p / 2 - Real.log T) + Wp)| ≤ 2 * Lc := by
    have hc0 := c2_nonneg hp
    have hc1 := c2_le_one hp
    have h1 : |b p * (Real.log p / 2 - Real.log T)| ≤ Real.log T := by
      rw [abs_mul]
      have h2 : |Real.log p / 2 - Real.log T| ≤ Real.log T := by
        rw [abs_le]; constructor <;> linarith
      calc |b p| * |Real.log p / 2 - Real.log T| ≤ 1 * Real.log T :=
            mul_le_mul hbp h2 (abs_nonneg _) zero_le_one
        _ = Real.log T := one_mul _
    rw [abs_mul, abs_of_nonneg hc0]
    calc c2 p * |b p * (Real.log p / 2 - Real.log T) + Wp|
        ≤ 1 * (Real.log T + Lc) :=
          mul_le_mul hc1 ((abs_add_le _ _).trans (add_le_add h1 hWp_le)) (abs_nonneg _) zero_le_one
      _ ≤ 2 * Lc := by linarith
  -- the forward primes
  set e : ℕ → ℝ := fun q => (if q = p then 0 else f q * innerG θ T b p q) -
    f q * c2 q * (B0 + (1 + b p) * (Real.log q / 2)) with he
  have hdiff : tQ θ R T b f p - tQ0 θ R T b f p =
      -(f p * (c2 p * (b p * (Real.log p / 2 - Real.log T) + Wp))) + ∑ q ∈ PR, e q := by
    unfold tQ tQ0
    rw [hdiag, he, Finset.sum_sub_distrib]
    have h1 : ∑ q ∈ PR, f q * c2 q * (B0 + (1 + b p) * (Real.log q / 2)) =
        B0 * (∑ q ∈ PR, f q * c2 q) + (1 + b p) * ∑ q ∈ PR, f q * c2 q * (Real.log q / 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [h1]
    ring
  have he_le : ∀ q ∈ PR, |e q| ≤ 3 * Av * c2 q + (if q = p then 5 * Av * Lc else 0) := by
    intro q hq
    obtain ⟨hqR, hqp⟩ := Finset.mem_filter.mp hq
    have hc0 := c2_nonneg hqp
    have hc1 := c2_le_one hqp
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
    by_cases h : q = p
    · rw [if_pos h, he]
      simp only []
      rw [if_pos h, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_nonneg hc0]
      have h2 : |B0 + (1 + b p) * (Real.log q / 2)| ≤ 5 * Lc := by
        have h3 : |(1 + b p) * (Real.log q / 2)| ≤ Lc := by
          rw [h, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.log (p:ℝ) / 2)]
          have h4 : |1 + b p| ≤ 2 := by
            have := abs_le.mp hbp
            rw [abs_le]; constructor <;> linarith
          calc |1 + b p| * (Real.log p / 2) ≤ 2 * (Real.log T / 2) :=
                mul_le_mul h4 (by linarith) (by linarith) (by norm_num)
            _ ≤ Lc := by linarith
        calc |B0 + (1 + b p) * (Real.log q / 2)| ≤ |B0| + |(1 + b p) * (Real.log q / 2)| :=
              abs_add_le _ _
          _ ≤ 4 * Lc + Lc := add_le_add hB0_le h3
          _ = 5 * Lc := by ring
      have h5 : |f q| * c2 q * |B0 + (1 + b p) * (Real.log q / 2)| ≤ Av * 1 * (5 * Lc) :=
        mul_le_mul (mul_le_mul (hfbd q) hc1 hc0 hAv) h2 (abs_nonneg _) (by positivity)
      have h6 : 0 ≤ 3 * Av * c2 q := by positivity
      linarith
    · rw [if_neg h, add_zero, he]
      simp only []
      rw [if_neg h, innerG_off hT hθ0 b hbsq hbsupp hp hqp h, hb1]
      -- the two exclusions
      have hS1 : |(∑ t ∈ Pθ, if t = p ∨ t = q then 0 else b t * c2 t) - Sm| ≤ 2 := by
        rw [hSm, ← Finset.sum_sub_distrib]
        calc |∑ t ∈ Pθ, ((if t = p ∨ t = q then 0 else b t * c2 t) - b t * c2 t)|
            ≤ ∑ t ∈ Pθ, ((if t = p then (1:ℝ) else 0) + (if t = q then 1 else 0)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
              have htp := (Finset.mem_filter.mp ht).2
              have hbt : |b t * c2 t| ≤ 1 := by
                rw [abs_mul, abs_of_nonneg (c2_nonneg htp)]
                exact mul_le_one₀ (hbbd t) (c2_nonneg htp) (c2_le_one htp)
              by_cases h1 : t = p
              · rw [if_pos (Or.inl h1), if_pos h1, zero_sub, abs_neg]
                have : (0:ℝ) ≤ (if t = q then 1 else 0) := by split_ifs <;> norm_num
                linarith
              · by_cases h2 : t = q
                · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_sub, abs_neg]
                  linarith
                · rw [if_neg (by tauto), if_neg h1, if_neg h2, sub_self, abs_zero]
                  norm_num
          _ = (∑ t ∈ Pθ, if t = p then (1:ℝ) else 0) + ∑ t ∈ Pθ, if t = q then (1:ℝ) else 0 :=
              Finset.sum_add_distrib
          _ ≤ 1 + 1 := by
              refine add_le_add ?_ ?_
              · rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
              · rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
          _ = 2 := by norm_num
      have hS2 : |(∑ t ∈ Pθ, if t = q then 0 else b (p * t) * c2 t) - Wp| ≤ 1 := by
        rw [hWp, ← Finset.sum_sub_distrib]
        calc |∑ t ∈ Pθ, ((if t = q then 0 else b (p * t) * c2 t) - b (p * t) * c2 t)|
            ≤ ∑ t ∈ Pθ, (if t = q then (1:ℝ) else 0) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
              have htp := (Finset.mem_filter.mp ht).2
              by_cases h2 : t = q
              · rw [if_pos h2, if_pos h2, zero_sub, abs_neg, abs_mul, abs_of_nonneg (c2_nonneg htp)]
                exact mul_le_one₀ (hbbd _) (c2_nonneg htp) (c2_le_one htp)
              · rw [if_neg h2, if_neg h2, sub_self, abs_zero]
          _ ≤ 1 := by
              rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
      have key : f q * (c2 q * (1 * (Real.log p - Real.log T + Real.log q / 2) +
            (∑ t ∈ Pθ, if t = p ∨ t = q then 0 else b t * c2 t) +
            b p * (Real.log q / 2 - Real.log T) +
            ∑ t ∈ Pθ, if t = q then 0 else b (p * t) * c2 t)) -
          f q * c2 q * (B0 + (1 + b p) * (Real.log q / 2)) =
          f q * c2 q * (((∑ t ∈ Pθ, if t = p ∨ t = q then 0 else b t * c2 t) - Sm) +
            ((∑ t ∈ Pθ, if t = q then 0 else b (p * t) * c2 t) - Wp)) := by
        rw [hB0]; ring
      rw [key, abs_mul, abs_mul, abs_of_nonneg hc0]
      calc |f q| * c2 q * |((∑ t ∈ Pθ, if t = p ∨ t = q then 0 else b t * c2 t) - Sm) +
            ((∑ t ∈ Pθ, if t = q then 0 else b (p * t) * c2 t) - Wp)|
          ≤ Av * c2 q * (2 + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hfbd q) hc0)
              ((abs_add_le _ _).trans (add_le_add hS1 hS2)) (abs_nonneg _) (by positivity)
        _ = 3 * Av * c2 q := by ring
  have hsum_le : |∑ q ∈ PR, e q| ≤ 8 * Av * Lc := by
    calc |∑ q ∈ PR, e q| ≤ ∑ q ∈ PR, (3 * Av * c2 q + (if q = p then 5 * Av * Lc else 0)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum he_le)
      _ = 3 * Av * (∑ q ∈ PR, c2 q) + ∑ q ∈ PR, (if q = p then 5 * Av * Lc else 0) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 3 * Av * Lc + 5 * Av * Lc := by
          refine add_le_add (mul_le_mul_of_nonneg_left (sum_c2_le_log hT hR0 hR1) (by positivity)) ?_
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · positivity
      _ = 8 * Av * Lc := by ring
  rw [hdiff]
  calc |-(f p * (c2 p * (b p * (Real.log p / 2 - Real.log T) + Wp))) + ∑ q ∈ PR, e q|
      ≤ |f p * (c2 p * (b p * (Real.log p / 2 - Real.log T) + Wp))| + |∑ q ∈ PR, e q| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
    _ ≤ Av * (2 * Lc) + 8 * Av * Lc := by
        refine add_le_add ?_ hsum_le
        rw [abs_mul]
        exact mul_le_mul (hfbd p) hN_le (abs_nonneg _) hAv
    _ = 10 * Av * Lc := by ring

/-- The public main term is close to the sum of products of one-prime sums. -/
theorem MM_triple_close {θ R h T : ℝ} (hT : 1 < T) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hR0 : 0 ≤ R)
    (hR1 : R ≤ 1) (hh1 : h ≤ 1) (b f a : ℕ → ℝ) {Av : ℝ} (hb1 : b 1 = 1)
    (hbsq : ∀ k, b k ≠ 0 → Squarefree k) (hbsupp : ∀ k, b k ≠ 0 → k ∈ Krange θ T)
    (hbbd : ∀ k, |b k| ≤ 1) (hf : ∀ m, f m ≠ 0 → m.Prime ∧ m ∈ Krange R T)
    (hfbd : ∀ m, |f m| ≤ Av) (ha : ∀ n, a n ≠ 0 → n.Prime ∧ n ∈ Finset.Icc 1 ⌊T ^ h⌋₊) :
    |WPD.MM T (coefSf θ R T b f) a - (Real.log T)⁻¹ ^ 2 *
        ∑ p ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime, a p / p * tQ0 θ R T b f p| ≤
      (Real.log T)⁻¹ ^ 2 * (10 * Av * (Real.log T + mertC) *
        ∑ p ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime, |a p / p|) := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hT0 : (0:ℝ) < T := by linarith
  rw [MM_triple hT b f a hf ha, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_pos.mpr hL).le 2)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_pos.mpr hL).le 2)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  obtain ⟨hpm, hpp⟩ := Finset.mem_filter.mp hp
  have hpT : (p:ℝ) ≤ T := by
    have h1 : (p:ℝ) ≤ (⌊T ^ h⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hpm).2
    have h2 : (⌊T ^ h⌋₊ : ℝ) ≤ T ^ h := Nat.floor_le (Real.rpow_nonneg hT0.le h)
    have h3 : T ^ h ≤ T ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hT.le hh1
    rw [Real.rpow_one] at h3
    linarith
  rw [← mul_sub, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (tQ_sub_le hT hθ0 hθ1 hR0 hR1 b f hb1 hbsq hbsupp hbbd hf hfbd hpp hpT) (abs_nonneg _)

#print axioms MM_triple
#print axioms tQ_sub_le
#print axioms MM_triple_close
end Frontier580
end
