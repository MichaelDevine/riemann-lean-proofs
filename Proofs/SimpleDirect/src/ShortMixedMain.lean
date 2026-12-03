/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The limit of the public main term `MM T (coefSf b f) a` for the mollifier `b` of taper power
   `n + 1` and length `θ`, the forward one-prime kernel `K_v` with the primes below `T^δ(T)`
   removed, and the conjugated one-prime kernel `K_w` (`tripleMM_tendsto`). The value is
   `tripleValue`. The limit of the main term of the mollifier alone enters as a hypothesis. -/
import ShortMixedLimit
noncomputable section
open MeasureTheory Filter Topology Distinct67 Distinct67.WPB.MB Distinct67.WPD.MMAux
open BHB (Krange ymol)
open scoped BigOperators
namespace Frontier580
set_option maxRecDepth 100000

/-- The limit of the triple main term. `mp` is the limit of the main term of the mollifier
alone. -/
def tripleValue (n : ℕ) (θ : ℝ) (Kv Kw : (Fin 1 → ℝ) → ℝ) (mp : ℝ) : ℝ :=
  (∫ x in Set.Ici (0 : Fin 1 → ℝ), Kw x * (x 0 * Kv x)) * mp +
    ((((∫ x in Set.Ici (0 : Fin 1 → ℝ), Kw x * (x 0 - 1)) +
        ∫ x in Set.Ici (0 : Fin 1 → ℝ), Kw x * Pc (Polynomial.X ^ (n + 1)) θ (x 0)) +
        (∫ x in Set.Ici (0 : Fin 1 → ℝ), Kw x) * (-(θ / ((n:ℝ) + 2)))) +
        ∫ x in Set.Ici (0 : Fin 2 → ℝ), pairKernel n θ Kw x) *
      (∫ x in Set.Ici (0 : Fin 1 → ℝ), Kv x * x 0) +
    ((∫ x in Set.Ici (0 : Fin 1 → ℝ), Kw x) -
        ∫ x in Set.Ici (0 : Fin 1 → ℝ), Kw x * Pc (Polynomial.X ^ (n + 1)) θ (x 0)) *
      ∫ x in Set.Ici (0 : Fin 1 → ℝ), Kv x * (x 0 ^ 2 / 2)

theorem tendsto_of_close {F G B : ℝ → ℝ} {v : ℝ} (hF : Tendsto F atTop (𝓝 v))
    (hB : Tendsto B atTop (𝓝 0)) (h : ∀ᶠ T : ℝ in atTop, |G T - F T| ≤ B T) :
    Tendsto G atTop (𝓝 v) := by
  have herr : Tendsto (fun T => G T - F T) atTop (𝓝 0) :=
    squeeze_zero_norm' (h.mono fun T hT => by rwa [Real.norm_eq_abs]) hB
  have := hF.add herr
  rw [add_zero] at this
  exact this.congr fun T => by ring

theorem un_gt_of_not_mem {s T : ℝ} (hT : 1 < T) {p : ℕ} (hp1 : 1 ≤ p)
    (hp : p ∉ Finset.Icc 1 ⌊T ^ s⌋₊) : s < un T p := by
  have hT0 : (0:ℝ) < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos hT
  have hlt : ⌊T ^ s⌋₊ < p := by
    by_contra h
    exact hp (Finset.mem_Icc.mpr ⟨hp1, not_lt.mp h⟩)
  have h1 : T ^ s < (p:ℝ) := Nat.lt_of_floor_lt hlt
  have h2 : Real.log (T ^ s) < Real.log (p:ℝ) :=
    Real.log_lt_log (Real.rpow_pos_of_pos hT0 s) h1
  rw [Real.log_rpow hT0] at h2
  unfold un
  rw [lt_div_iff₀ hL]
  exact h2

/-- The identity between the regrouped main term and the products of one-prime sums. -/
theorem triple_identity (n : ℕ) {θ R h T : ℝ} (hθ : 0 < θ) (hT : 1 < T)
    (Kv Kw : (Fin 1 → ℝ) → ℝ) (hKw : FnRegular Kw) (hKwh : ∀ u, Kw u ≠ 0 → ∑ i, u i ≤ h) (δT : ℝ) :
    (Real.log T)⁻¹ ^ 2 * ∑ p ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime,
        WPD.kernCoef 1 Kw T p / p *
          tQ0 θ R T (molB n θ T) (bigCoef (T ^ δT) (WPD.kernCoef 1 Kv T)) p =
      ((Real.log T)⁻¹ * ∑ p ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime,
          lam p * ((if T ^ δT ≤ (p:ℝ) then 1 else 0) *
            (Kw (fun _ => un T p) * (un T p * Kv (fun _ => un T p))))) *
        ((Real.log T)⁻¹ ^ 2 * ∑ m ∈ Krange θ T, molB n θ T m * cexp T m 1) +
      (((((Real.log T)⁻¹ * ∑ p ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime,
            lam p * (Kw (fun _ => un T p) * (un T p - 1))) +
          (Real.log T)⁻¹ * ∑ p ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime,
            lam p * (Kw (fun _ => un T p) * Pc (Polynomial.X ^ (n + 1)) θ (un T p))) +
          ((Real.log T)⁻¹ * ∑ p ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime,
            lam p * Kw (fun _ => un T p)) *
            ((Real.log T)⁻¹ * ∑ t ∈ (Krange θ T).filter Nat.Prime, molB n θ T t * c2 t)) +
          (Real.log T)⁻¹ ^ 2 * ∑ w ∈ distinctPrimeTuples 2 (T ^ max h θ),
            lam (w 0) * c2 (w 1) * pairKernel n θ Kw (fun i => un T (w i))) *
        ((Real.log T)⁻¹ * ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
          c2 q * ((if T ^ δT ≤ (q:ℝ) then 1 else 0) * (Kv (fun _ => un T q) * un T q))) +
      (((Real.log T)⁻¹ * ∑ p ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime,
          lam p * Kw (fun _ => un T p)) -
        (Real.log T)⁻¹ * ∑ p ∈ (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime,
          lam p * (Kw (fun _ => un T p) * Pc (Polynomial.X ^ (n + 1)) θ (un T p))) *
        ((Real.log T)⁻¹ * ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
          c2 q * ((if T ^ δT ≤ (q:ℝ) then 1 else 0) *
            (Kv (fun _ => un T q) * (un T q ^ 2 / 2)))) := by
  have hP : Polynomial.eval 0 (Polynomial.X ^ (n + 1) : Polynomial ℝ) = 0 := by simp
  have hL0 : 0 < Real.log T := Real.log_pos hT
  have hLne : Real.log T ≠ 0 := hL0.ne'
  set Ph := (Finset.Icc 1 ⌊T ^ h⌋₊).filter Nat.Prime with hPh
  set Pθ := (Krange θ T).filter Nat.Prime with hPθ
  set m0 := (Real.log T)⁻¹ ^ 2 * ∑ m ∈ Krange θ T, molB n θ T m * cexp T m 1 with hm0
  set sm := (Real.log T)⁻¹ * ∑ t ∈ Pθ, molB n θ T t * c2 t with hsm
  set v1 := (Real.log T)⁻¹ * ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
    c2 q * ((if T ^ δT ≤ (q:ℝ) then 1 else 0) * (Kv (fun _ => un T q) * un T q)) with hv1
  set v2 := (Real.log T)⁻¹ * ∑ q ∈ (Finset.Icc 1 ⌊T ^ R⌋₊).filter Nat.Prime,
    c2 q * ((if T ^ δT ≤ (q:ℝ) then 1 else 0) * (Kv (fun _ => un T q) * (un T q ^ 2 / 2))) with hv2
  -- pointwise facts
  have hap : ∀ p ∈ Ph, WPD.kernCoef 1 Kw T p / p =
      (Real.log T)⁻¹ * (lam p * Kw (fun _ => un T p)) := by
    intro p hp
    have hpp := (Finset.mem_filter.mp hp).2
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    rw [kern_one_prime Kw T hpp]
    unfold un lam
    field_simp
  have hfp : ∀ p : ℕ, p.Prime → bigCoef (T ^ δT) (WPD.kernCoef 1 Kv T) p =
      (if T ^ δT ≤ (p:ℝ) then 1 else 0) * (un T p * Kv (fun _ => un T p)) := fun p hpp => by
    rw [big_prime _ _ hpp, kern_one_prime Kv T hpp]
  have hlog : ∀ p : ℕ, Real.log (p:ℝ) = un T p * Real.log T := fun p => by
    unfold un; field_simp
  have hM0e : ∑ m ∈ Krange θ T, molB n θ T m * cexp T m 1 = Real.log T ^ 2 * m0 := by
    rw [hm0]; field_simp
  have hSm : ∑ t ∈ Pθ, molB n θ T t * c2 t = Real.log T * sm := by
    rw [hsm, ← mul_assoc, mul_inv_cancel₀ hLne, one_mul]
  have hV1 : ∑ q ∈ (Krange R T).filter Nat.Prime,
      bigCoef (T ^ δT) (WPD.kernCoef 1 Kv T) q * c2 q = Real.log T * v1 := by
    rw [hv1, ← mul_assoc, mul_inv_cancel₀ hLne, one_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hfp q (Finset.mem_filter.mp hq).2]
    ring
  have hV2 : ∑ q ∈ (Krange R T).filter Nat.Prime,
      bigCoef (T ^ δT) (WPD.kernCoef 1 Kv T) q * c2 q * (Real.log q / 2) =
      Real.log T ^ 2 * v2 := by
    rw [hv2, pow_two, mul_assoc, ← mul_assoc (Real.log T) (Real.log T)⁻¹, mul_inv_cancel₀ hLne,
      one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hfp q (Finset.mem_filter.mp hq).2, hlog q]
    ring
  have hW : ∀ p : ℕ, p.Prime → ∑ t ∈ Pθ, molB n θ T (p * t) * c2 t =
      ∑ t ∈ Pθ, (if t = p then 0 else Pc (Polynomial.X ^ (n + 1)) θ (un T p + un T t)) * c2 t :=
    fun p hpp => Finset.sum_congr rfl fun t ht => by
      rw [molB_two_primes n hθ hT hpp (Finset.mem_filter.mp ht).2]
  -- the two-prime sum as a double sum over the primes
  have hs4e : ∑ w ∈ distinctPrimeTuples 2 (T ^ max h θ),
      lam (w 0) * c2 (w 1) * pairKernel n θ Kw (fun i => un T (w i)) =
      ∑ p ∈ Ph, (lam p * Kw (fun _ => un T p)) *
        ∑ t ∈ Pθ, (if t = p then 0 else Pc (Polynomial.X ^ (n + 1)) θ (un T p + un T t)) * c2 t := by
    set PY := (Finset.Icc 1 ⌊T ^ max h θ⌋₊).filter Nat.Prime with hPY
    have hsubh : Ph ⊆ PY := by
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1,
        (Finset.mem_Icc.mp h1).2.trans (Nat.floor_le_floor
          (Real.rpow_le_rpow_of_exponent_le hT.le (le_max_left h θ)))⟩, h2⟩
    have hsubθ : Pθ ⊆ PY := by
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      have h1' : p ∈ Finset.Icc 1 ⌊T ^ θ⌋₊ := h1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1').1,
        (Finset.mem_Icc.mp h1').2.trans (Nat.floor_le_floor
          (Real.rpow_le_rpow_of_exponent_le hT.le (le_max_right h θ)))⟩, h2⟩
    let F : ℕ → ℕ → ℝ := fun p t => lam p * c2 t *
      (Kw (fun _ => un T p) * ind (un T t) * Pc (Polynomial.X ^ (n + 1)) θ (un T p + un T t))
    have e1 : ∑ w ∈ distinctPrimeTuples 2 (T ^ max h θ),
        lam (w 0) * c2 (w 1) * pairKernel n θ Kw (fun i => un T (w i)) =
        ∑ w ∈ distinctPrimeTuples 2 (T ^ max h θ), F (w 0) (w 1) := rfl
    rw [e1, sum_dpt_two]
    have hred : ∑ p ∈ PY, ∑ t ∈ PY, (if t = p then 0 else F p t) =
        ∑ p ∈ Ph, ∑ t ∈ PY, (if t = p then 0 else F p t) := by
      symm
      refine Finset.sum_subset hsubh fun p hpY hpn => ?_
      have hpp := (Finset.mem_filter.mp hpY).2
      have hnm : p ∉ Finset.Icc 1 ⌊T ^ h⌋₊ := fun hm => hpn (Finset.mem_filter.mpr ⟨hm, hpp⟩)
      have hgt := un_gt_of_not_mem hT hpp.one_lt.le hnm
      have hK0 : Kw (fun _ => un T p) = 0 := by
        by_contra hne
        have := (support_one hKw hKwh _ hne 0).2
        linarith
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases h1 : t = p
      · rw [if_pos h1]
      · rw [if_neg h1]
        change lam p * c2 t * (Kw (fun _ => un T p) * ind (un T t) *
          Pc (Polynomial.X ^ (n + 1)) θ (un T p + un T t)) = 0
        rw [hK0]; ring
    rw [hred]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (Finset.mem_filter.mp hp).2
    have hred2 : ∑ t ∈ PY, (if t = p then 0 else F p t) =
        ∑ t ∈ Pθ, (if t = p then 0 else F p t) := by
      symm
      refine Finset.sum_subset hsubθ fun t htY htn => ?_
      have htp := (Finset.mem_filter.mp htY).2
      have hnm : t ∉ Finset.Icc 1 ⌊T ^ θ⌋₊ := fun hm => htn (Finset.mem_filter.mpr ⟨hm, htp⟩)
      have hgt := un_gt_of_not_mem hT htp.one_lt.le hnm
      by_cases h1 : t = p
      · rw [if_pos h1]
      · rw [if_neg h1]
        have hPc0 : Pc (Polynomial.X ^ (n + 1)) θ (un T p + un T t) = 0 :=
          Pc_eq_zero hP hθ (by have := un_nonneg' hT p; linarith)
        change lam p * c2 t * (Kw (fun _ => un T p) * ind (un T t) *
          Pc (Polynomial.X ^ (n + 1)) θ (un T p + un T t)) = 0
        rw [hPc0]; ring
    rw [hred2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    by_cases h1 : t = p
    · rw [if_pos h1, if_pos h1]; ring
    · rw [if_neg h1, if_neg h1]
      change lam p * c2 t * (Kw (fun _ => un T p) * ind (un T t) *
        Pc (Polynomial.X ^ (n + 1)) θ (un T p + un T t)) = _
      rw [ind_of_nonneg (un_nonneg' hT t)]
      ring
  -- assemble
  have h1 : ∑ p ∈ Ph, WPD.kernCoef 1 Kw T p / p *
      tQ0 θ R T (molB n θ T) (bigCoef (T ^ δT) (WPD.kernCoef 1 Kv T)) p =
      ∑ p ∈ Ph, (Real.log T)⁻¹ * (lam p * Kw (fun _ => un T p)) *
        (((if T ^ δT ≤ (p:ℝ) then 1 else 0) * (un T p * Kv (fun _ => un T p))) *
            (Real.log T ^ 2 * m0) +
          ((un T p * Real.log T - Real.log T) -
              Real.log T * (-Pc (Polynomial.X ^ (n + 1)) θ (un T p)) + Real.log T * sm +
              ∑ t ∈ Pθ, (if t = p then 0 else
                Pc (Polynomial.X ^ (n + 1)) θ (un T p + un T t)) * c2 t) * (Real.log T * v1) +
          (1 + -Pc (Polynomial.X ^ (n + 1)) θ (un T p)) * (Real.log T ^ 2 * v2)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (Finset.mem_filter.mp hp).2
    unfold tQ0
    rw [hap p hp, hfp p hpp, molB_prime_Pc n hθ hT hpp, hM0e, hV1, hV2, hSm, hW p hpp, hlog p]
  have h2 := triple_algebra Ph (fun p => lam p * Kw (fun _ => un T p))
    (fun p => (if T ^ δT ≤ (p:ℝ) then 1 else 0) * (un T p * Kv (fun _ => un T p)))
    (fun p => un T p) (fun p => Pc (Polynomial.X ^ (n + 1)) θ (un T p))
    (fun p => ∑ t ∈ Pθ, (if t = p then 0 else
      Pc (Polynomial.X ^ (n + 1)) θ (un T p + un T t)) * c2 t)
    (Real.log T) m0 sm v1 v2 hLne
  simp only [] at h2
  rw [h1, h2, hs4e]
  have e1 : ∑ p ∈ Ph, lam p * Kw (fun _ => un T p) *
      ((if T ^ δT ≤ (p:ℝ) then 1 else 0) * (un T p * Kv (fun _ => un T p))) =
      ∑ p ∈ Ph, lam p * ((if T ^ δT ≤ (p:ℝ) then 1 else 0) *
        (Kw (fun _ => un T p) * (un T p * Kv (fun _ => un T p)))) :=
    Finset.sum_congr rfl fun p _ => by ring
  have e2 : ∑ p ∈ Ph, lam p * Kw (fun _ => un T p) * (un T p - 1) =
      ∑ p ∈ Ph, lam p * (Kw (fun _ => un T p) * (un T p - 1)) :=
    Finset.sum_congr rfl fun p _ => by ring
  have e3 : ∑ p ∈ Ph, lam p * Kw (fun _ => un T p) * Pc (Polynomial.X ^ (n + 1)) θ (un T p) =
      ∑ p ∈ Ph, lam p * (Kw (fun _ => un T p) * Pc (Polynomial.X ^ (n + 1)) θ (un T p)) :=
    Finset.sum_congr rfl fun p _ => by ring
  rw [e1, e2, e3]

#print axioms triple_identity
end Frontier580
end
