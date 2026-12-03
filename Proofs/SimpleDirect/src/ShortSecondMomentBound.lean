/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Second-moment vanishing over the zeros for `‖ζ′(ρ) X(ρ) / log T‖²` when `X` is a Dirichlet
   polynomial of length `T^θ` (`0 < θ < 1 / 2`) whose coefficients are eventually bounded by one
   and have rapidly vanishing divisor-weighted `L¹` norm `(1 + log T)^C ∑ |e_n| dtau_s(n) / n → 0`.
   Combines the transported second-moment reductions `S2_reduction`, `M2inf_sub_M2pred_le`, and
   `PrimeLin_sub_MainP` with crude non-cancelling bounds on `M2pred` (via `Jint_list` and
   `H0_moment`) and `MainP` (via `tsum_gcd_split` and the `BHB.Arith.DB` decay suite). -/
import ShortMainBound
import GramGammaReduction
import GramGammaBracket
import GramPrimeReduction

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open MeasureTheory Filter Topology Distinct67
open scoped BigOperators
namespace Frontier580

/-- Definitional unfolding of `FortyBoxTrace.BHB.M2.M2pred`. -/
theorem M2pred_def (g : FortyBoxTrace.Family) (w : BHB.Weight) (θ T : ℝ) :
    FortyBoxTrace.BHB.M2.M2pred g w θ T =
      ∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
        FortyBoxTrace.BHB.bcoef g θ T k₁ * FortyBoxTrace.BHB.bcoef g θ T k₂ *
          ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)) *
          BHB.M2.Jint w T (BHB.M2.aOf k₁ k₂) (BHB.M2.qOf k₁ k₂) := rfl

/-- Definitional unfolding of `FortyBoxTrace.BHB.MainP`. -/
theorem MainP_def (g : FortyBoxTrace.Family) (h : ℝ → ℝ) (θ T : ℝ) :
    FortyBoxTrace.BHB.MainP g h θ T =
      -2 * ∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
        ((FortyBoxTrace.BHB.bcoef g θ T k₁ * FortyBoxTrace.BHB.bcoef g θ T k₂ / k₂ : ℝ) : ℂ) *
          ∑' M : ℕ, (BHB.Acoef k₁ k₂ M : ℂ) *
            BHB.wmean h T ((M : ℝ) * k₁ / k₂) (BHB.rmean k₂ (M * k₁)) := rfl

/-- The squared field `‖ζ′(z) X(z) / log T‖²` for a bounded coefficient family `g`. -/
def secondField (g : FortyBoxTrace.Family) (θ : ℝ) : ℝ → ℂ → ℝ := fun T z =>
  ‖deriv riemannZeta z * FortyBoxTrace.BHB.Bmol g θ T z / (Real.log T : ℂ)‖ ^ 2

/-- If both `M2pred` and `MainP` of a bounded coefficient family of length below `1 / 2` are
`o(T log³ T)`, the mean over the zeros of `‖ζ′ X / log T‖²` tends to zero under RH. -/
theorem second_moment_zero (rh : RiemannHypothesis) (w : BHB.Weight) (g : FortyBoxTrace.Family)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (hm2 : ∀ η > 0, ∀ᶠ T : ℝ in atTop,
      |FortyBoxTrace.BHB.M2.M2pred g w θ T| ≤ η * T * Real.log T ^ 3)
    (hmp : ∀ η > 0, ∀ᶠ T : ℝ in atTop,
      ‖FortyBoxTrace.BHB.MainP g w.h θ T‖ ≤ η * T * Real.log T ^ 3) :
    MomentLimit w.toHeightWeight (secondField g θ) 0 := by
  intro ε hε
  have hπ : 0 < Real.pi := Real.pi_pos
  set δ : ℝ := ε / (10 * Real.pi) with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨T1, h1⟩ := FortyBoxTrace.BHB.S2_reduction g rh w hθ hθ' δ hδ
  obtain ⟨T2, h2⟩ := FortyBoxTrace.BHB.PrimeLin_sub_MainP g w hθ hθ' δ hδ
  obtain ⟨T3, h3⟩ := BHB.Red.negl_of_power (by linarith : 1 / 2 + θ < 1) 5
    (FortyBoxTrace.BHB.M2.M2inf_sub_M2pred_le g w hθ hθ') hδ
  filter_upwards [eventually_ge_atTop T1, eventually_ge_atTop T2, eventually_ge_atTop T3,
    hm2 δ hδ, hmp δ hδ, eventually_ge_atTop (3 : ℝ)] with T hT1 hT2 hT3 hN hQ hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hL1 : 1 ≤ Real.log T := BHB.Red.one_le_log_of_three_le hT
  have hL : 0 < Real.log T := by linarith
  have hL2 : 0 < Real.log T ^ 2 := sq_pos_of_pos hL
  have hL3 : 1 ≤ Real.log T ^ 3 := one_le_pow₀ hL1
  have hsum := FortyBoxTrace.BHB.Red.summable_S2 g rh w hθ (by linarith : (2 : ℝ) ≤ T)
  refine ⟨FortyBoxTrace.BHB.S2 g w.h θ T / Real.log T ^ 2, ?_, ?_⟩
  · refine (hsum.hasSum.div_const (Real.log T ^ 2)).congr_fun fun z => ?_
    simp only [secondField, TMA.cw, norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, div_pow]
    ring
  · rw [mul_zero, zero_mul, sub_zero, abs_div, abs_of_pos hL2, div_le_iff₀ hL2]
    let S := FortyBoxTrace.BHB.S2 g w.h θ T
    let M := FortyBoxTrace.BHB.M2inf g w.h θ T
    let P := FortyBoxTrace.BHB.PrimeLin g w.h θ T
    let N := FortyBoxTrace.BHB.M2.M2pred g w θ T
    let Q := FortyBoxTrace.BHB.MainP g w.h θ T
    have b1 : |S - (M + P.re)| ≤ δ * T * Real.log T ^ 3 := h1 T hT1
    have b2 : |M - N| ≤ δ * T * Real.log T ^ 3 :=
      (h3 T hT3).trans (le_mul_of_one_le_right (by positivity) hL3)
    have b3 : |N| ≤ δ * T * Real.log T ^ 3 := hN
    have b4 : |P.re - Q.re| ≤ δ * T * Real.log T ^ 3 := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm (P - Q)).trans (h2 T hT2)
    have b5 : |Q.re| ≤ δ * T * Real.log T ^ 3 :=
      (Complex.abs_re_le_norm Q).trans hQ
    have hsplit : S = (S - (M + P.re)) + (M - N) + N + (P.re - Q.re) + Q.re := by ring
    have habs : |S| ≤ |S - (M + P.re)| + |M - N| + |N| + |P.re - Q.re| + |Q.re| := by
      have a1 := abs_add_le ((S - (M + P.re)) + (M - N) + N + (P.re - Q.re)) Q.re
      have a2 := abs_add_le ((S - (M + P.re)) + (M - N) + N) (P.re - Q.re)
      have a3 := abs_add_le ((S - (M + P.re)) + (M - N)) N
      have a4 := abs_add_le (S - (M + P.re)) (M - N)
      rw [← hsplit] at a1
      linarith
    calc |S| ≤ 5 * (δ * T * Real.log T ^ 3) := by linarith
      _ = ε * TMA.Dsc T * Real.log T ^ 2 := by
        rw [hδ_def]
        unfold TMA.Dsc
        field_simp
        ring

/-! ### Divisor-weighted GCD pair sum -/

/-- Harmonic bound for `∑_{1 ≤ k₁ ≤ N} gcd(k₁, k₂) / k₁`. -/
theorem sum_gcd_div_le (N : ℕ) {k₂ : ℕ} (hk₂ : 1 ≤ k₂) :
    ∑ k₁ ∈ Finset.Icc 1 N, (Nat.gcd k₁ k₂ : ℝ) / (k₁ : ℝ) ≤
      BHB.Arith.dtau 2 k₂ * (1 + Real.log N) := by
  have hk₂0 : k₂ ≠ 0 := by omega
  have hpt : ∀ k₁ ∈ Finset.Icc 1 N,
      (Nat.gcd k₁ k₂ : ℝ) / (k₁ : ℝ) ≤
        ∑ d ∈ k₂.divisors, if d ∣ k₁ then (d : ℝ) / (k₁ : ℝ) else 0 := by
    intro k₁ _
    have hd_mem : Nat.gcd k₁ k₂ ∈ k₂.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k₁ k₂, hk₂0⟩
    have hle := Finset.single_le_sum
      (f := fun d : ℕ => if d ∣ k₁ then (d : ℝ) / (k₁ : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hd_mem
    simpa [Nat.gcd_dvd_left k₁ k₂] using hle
  have hdiv : ∀ d ∈ k₂.divisors,
      (∑ k₁ ∈ Finset.Icc 1 N, if d ∣ k₁ then (d : ℝ) / (k₁ : ℝ) else 0) ≤ 1 + Real.log N := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    rw [← Finset.sum_filter]
    have hsub : (Finset.Icc 1 N).filter (fun k₁ => d ∣ k₁) ⊆
        (Finset.Icc 1 N).image (fun m => d * m) := by
      intro k₁ hk₁
      obtain ⟨hk₁I, m, rfl⟩ := Finset.mem_filter.mp hk₁
      obtain ⟨h1, hN⟩ := Finset.mem_Icc.mp hk₁I
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at h1
        · exact hm
      have hmN : m ≤ N := (Nat.le_mul_of_pos_left m hd1).trans hN
      exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hm1, hmN⟩)
    have hinj : Function.Injective (fun m : ℕ => d * m) :=
      fun a b hab => Nat.eq_of_mul_eq_mul_left hd1 hab
    calc ∑ k₁ ∈ (Finset.Icc 1 N).filter (fun k₁ => d ∣ k₁), (d : ℝ) / (k₁ : ℝ)
        ≤ ∑ k₁ ∈ (Finset.Icc 1 N).image (fun m => d * m), (d : ℝ) / (k₁ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ m ∈ Finset.Icc 1 N, (d : ℝ) / ((d * m : ℕ) : ℝ) :=
          Finset.sum_image fun a _ b _ h => hinj h
      _ = ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Nat.cast_mul]
          field_simp
      _ ≤ 1 + Real.log N := BHB.Arith.sum_Icc_one_div_le_one_add_log N
  calc ∑ k₁ ∈ Finset.Icc 1 N, (Nat.gcd k₁ k₂ : ℝ) / (k₁ : ℝ)
      ≤ ∑ k₁ ∈ Finset.Icc 1 N, ∑ d ∈ k₂.divisors,
          if d ∣ k₁ then (d : ℝ) / (k₁ : ℝ) else 0 := Finset.sum_le_sum hpt
    _ = ∑ d ∈ k₂.divisors, ∑ k₁ ∈ Finset.Icc 1 N,
          if d ∣ k₁ then (d : ℝ) / (k₁ : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _d ∈ k₂.divisors, (1 + Real.log N) := Finset.sum_le_sum hdiv
    _ = BHB.Arith.dtau 2 k₂ * (1 + Real.log N) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← BHB.Arith.dtau_two k₂]

theorem log_floor_ymol_le {θ T : ℝ} (hθ1 : θ ≤ 1) (hT : 1 ≤ T) :
    Real.log (⌊BHB.ymol θ T⌋₊ : ℝ) ≤ Real.log T := by
  rcases Nat.eq_zero_or_pos ⌊BHB.ymol θ T⌋₊ with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg hT
  · have hy0 : 0 ≤ BHB.ymol θ T := by unfold BHB.ymol; positivity
    have h1 : (⌊BHB.ymol θ T⌋₊ : ℝ) ≤ T := by
      calc (⌊BHB.ymol θ T⌋₊ : ℝ) ≤ BHB.ymol θ T := Nat.floor_le hy0
        _ = T ^ θ := rfl
        _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT hθ1
        _ = T := Real.rpow_one T
    exact Real.log_le_log (by exact_mod_cast hpos) h1

/-- Pair-sum bound collapsing the `k₁`-sum via `|b(k₁)| ≤ 1` and `sum_gcd_div_le`. -/
theorem pair_gcd_sum_le (g : FortyBoxTrace.Family) {θ T : ℝ} (hθ1 : θ ≤ 1)
    (hT : 1 ≤ T) (s₀ : ℕ) :
    ∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
      |FortyBoxTrace.BHB.bcoef g θ T k₁| * |FortyBoxTrace.BHB.bcoef g θ T k₂| *
        BHB.Arith.dtau s₀ k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      ≤ (1 + Real.log T) *
        ∑ k₂ ∈ BHB.Krange θ T,
          |FortyBoxTrace.BHB.bcoef g θ T k₂| * BHB.Arith.dtau (s₀ * 2) k₂ / (k₂ : ℝ) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k₂ hk₂ => ?_
  have hk₂1 : 1 ≤ k₂ := BHB.Red.one_le_of_mem_Krange hk₂
  have hk₂0 : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
  have hd0 : 0 ≤ BHB.Arith.dtau s₀ k₂ := BHB.Arith.dtau_nonneg s₀ k₂
  have hd2 : 0 ≤ BHB.Arith.dtau 2 k₂ := BHB.Arith.dtau_nonneg 2 k₂
  have hc0 : 0 ≤ |FortyBoxTrace.BHB.bcoef g θ T k₂| * BHB.Arith.dtau s₀ k₂ / (k₂ : ℝ) := by
    positivity
  have hlog : 1 + Real.log (⌊BHB.ymol θ T⌋₊ : ℝ) ≤ 1 + Real.log T := by
    linarith [log_floor_ymol_le hθ1 hT]
  have h1 : ∑ k₁ ∈ BHB.Krange θ T,
      |FortyBoxTrace.BHB.bcoef g θ T k₁| * |FortyBoxTrace.BHB.bcoef g θ T k₂| *
        BHB.Arith.dtau s₀ k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      ≤ (|FortyBoxTrace.BHB.bcoef g θ T k₂| * BHB.Arith.dtau s₀ k₂ / (k₂ : ℝ)) *
        ∑ k₁ ∈ Finset.Icc 1 ⌊BHB.ymol θ T⌋₊, (Nat.gcd k₁ k₂ : ℝ) / (k₁ : ℝ) := by
    rw [Finset.mul_sum]
    change ∑ k₁ ∈ BHB.Krange θ T, _ ≤ ∑ k₁ ∈ BHB.Krange θ T, _
    refine Finset.sum_le_sum fun k₁ hk₁ => ?_
    have hb₁ : |FortyBoxTrace.BHB.bcoef g θ T k₁| ≤ 1 := g.bounded θ T k₁ hk₁
    have hgk : 0 ≤ (Nat.gcd k₁ k₂ : ℝ) / (k₁ : ℝ) := by positivity
    calc |FortyBoxTrace.BHB.bcoef g θ T k₁| * |FortyBoxTrace.BHB.bcoef g θ T k₂| *
            BHB.Arith.dtau s₀ k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
        = (|FortyBoxTrace.BHB.bcoef g θ T k₂| * BHB.Arith.dtau s₀ k₂ / (k₂ : ℝ)) *
            (|FortyBoxTrace.BHB.bcoef g θ T k₁| * ((Nat.gcd k₁ k₂ : ℝ) / (k₁ : ℝ))) := by ring
      _ ≤ (|FortyBoxTrace.BHB.bcoef g θ T k₂| * BHB.Arith.dtau s₀ k₂ / (k₂ : ℝ)) *
            (1 * ((Nat.gcd k₁ k₂ : ℝ) / (k₁ : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb₁ hgk) hc0
      _ = (|FortyBoxTrace.BHB.bcoef g θ T k₂| * BHB.Arith.dtau s₀ k₂ / (k₂ : ℝ)) *
            ((Nat.gcd k₁ k₂ : ℝ) / (k₁ : ℝ)) := by ring
  calc ∑ k₁ ∈ BHB.Krange θ T,
        |FortyBoxTrace.BHB.bcoef g θ T k₁| * |FortyBoxTrace.BHB.bcoef g θ T k₂| *
          BHB.Arith.dtau s₀ k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      ≤ (|FortyBoxTrace.BHB.bcoef g θ T k₂| * BHB.Arith.dtau s₀ k₂ / (k₂ : ℝ)) *
          (BHB.Arith.dtau 2 k₂ * (1 + Real.log (⌊BHB.ymol θ T⌋₊ : ℝ))) :=
        h1.trans (mul_le_mul_of_nonneg_left (sum_gcd_div_le _ hk₂1) hc0)
    _ ≤ (|FortyBoxTrace.BHB.bcoef g θ T k₂| * BHB.Arith.dtau s₀ k₂ / (k₂ : ℝ)) *
          (BHB.Arith.dtau 2 k₂ * (1 + Real.log T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hd2) hc0
    _ = (1 + Real.log T) *
          (|FortyBoxTrace.BHB.bcoef g θ T k₂| *
            (BHB.Arith.dtau s₀ k₂ * BHB.Arith.dtau 2 k₂) / (k₂ : ℝ)) := by ring
    _ ≤ (1 + Real.log T) *
          (|FortyBoxTrace.BHB.bcoef g θ T k₂| * BHB.Arith.dtau (s₀ * 2) k₂ / (k₂ : ℝ)) := by
        have hL0 : 0 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (BHB.Arith.dtau_mul_dtau_le s₀ 2 k₂) (abs_nonneg _)) hk₂0)
          hL0

/-! ### Crude bound on `M2pred` -/

/-- Uniform `O(T log⁴ T)` bound on `BHB.M2.Jint w T a b` for `1 ≤ a, b ≤ T`. -/
theorem abs_Jint_le (w : BHB.Weight) : ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T ≥ T₀, ∀ a b : ℕ,
    1 ≤ a → (a : ℝ) ≤ T → 1 ≤ b → (b : ℝ) ≤ T →
    |BHB.M2.Jint w T a b| ≤ C * T * Real.log T ^ 4 := by
  obtain ⟨C₀, T₀, hH0⟩ := BHB.M2.H0_moment w
  let Ch : ℝ := max C₀ 0 + |w.kap1 / (2 * Real.pi)|
  have hCh0 : 0 ≤ Ch := by positivity
  let Lsum : List FortyBoxGram.Native.BrMon → ℝ := fun s => (s.map fun d => |d.c|).sum
  have hLsum0 : ∀ s, 0 ≤ Lsum s := by
    intro s
    induction s with
    | nil => simp [Lsum]
    | cons d s ih => simp only [Lsum, List.map_cons, List.sum_cons]; positivity
  refine ⟨Lsum FortyBoxGram.Native.brList * Ch, max T₀ 3,
    mul_nonneg (hLsum0 _) hCh0, fun T hT a b ha1 haT hb1 hbT => ?_⟩
  have hTT0 : T₀ ≤ T := (le_max_left T₀ 3).trans hT
  have hT3 : (3 : ℝ) ≤ T := (le_max_right T₀ 3).trans hT
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := BHB.Red.one_le_log_of_three_le hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hla0 : 0 ≤ Real.log a := Real.log_natCast_nonneg a
  have hlb0 : 0 ≤ Real.log b := Real.log_natCast_nonneg b
  have hlaT : Real.log a ≤ Real.log T := Real.log_le_log (by exact_mod_cast ha1) haT
  have hlbT : Real.log b ≤ Real.log T := Real.log_le_log (by exact_mod_cast hb1) hbT
  have hmom : ∀ j : ℕ, j ≤ 3 →
      |FortyBoxGram.Native.htMoment w T j| ≤ Ch * T * Real.log T ^ (j + 1) := by
    intro j hj
    have h1 := hH0 T hTT0 j hj
    change |FortyBoxGram.Native.htMoment w T j -
        w.kap1 / (2 * Real.pi) * T * Real.log T ^ (j + 1)| ≤ C₀ * T * Real.log T ^ j at h1
    have h2 : C₀ * T * Real.log T ^ j ≤ max C₀ 0 * T * Real.log T ^ (j + 1) := by
      have hc : C₀ ≤ max C₀ 0 := le_max_left _ _
      have hp : Real.log T ^ j ≤ Real.log T ^ (j + 1) := pow_le_pow_right₀ hL1 (Nat.le_succ j)
      calc C₀ * T * Real.log T ^ j ≤ max C₀ 0 * T * Real.log T ^ j :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hT0.le) (pow_nonneg hL0 j)
        _ ≤ max C₀ 0 * T * Real.log T ^ (j + 1) :=
            mul_le_mul_of_nonneg_left hp (by positivity)
    have h3 : |w.kap1 / (2 * Real.pi) * T * Real.log T ^ (j + 1)| =
        |w.kap1 / (2 * Real.pi)| * T * Real.log T ^ (j + 1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hT0.le, abs_of_nonneg (pow_nonneg hL0 _)]
    have htri : |FortyBoxGram.Native.htMoment w T j| ≤
        |FortyBoxGram.Native.htMoment w T j -
          w.kap1 / (2 * Real.pi) * T * Real.log T ^ (j + 1)| +
        |w.kap1 / (2 * Real.pi) * T * Real.log T ^ (j + 1)| := by
      simpa using abs_add_le
        (FortyBoxGram.Native.htMoment w T j -
          w.kap1 / (2 * Real.pi) * T * Real.log T ^ (j + 1))
        (w.kap1 / (2 * Real.pi) * T * Real.log T ^ (j + 1))
    calc |FortyBoxGram.Native.htMoment w T j|
        ≤ max C₀ 0 * T * Real.log T ^ (j + 1) +
            |w.kap1 / (2 * Real.pi)| * T * Real.log T ^ (j + 1) := by
          linarith [htri, h1.trans h2, h3]
      _ = Ch * T * Real.log T ^ (j + 1) := by dsimp [Ch]; ring
  have hterm : ∀ d ∈ FortyBoxGram.Native.brList,
      |d.c * Real.log a ^ d.m * Real.log b ^ d.n * FortyBoxGram.Native.htMoment w T d.q| ≤
        |d.c| * Ch * T * Real.log T ^ 4 := by
    intro d hd
    have hdeg : d.q + d.m + d.n ≤ 3 := FortyBoxGram.Native.br_degree d hd
    have hq3 : d.q ≤ 3 := by omega
    have h4 : d.m + d.n + (d.q + 1) ≤ 4 := by omega
    have hm_le : Real.log a ^ d.m ≤ Real.log T ^ d.m := pow_le_pow_left₀ hla0 hlaT d.m
    have hn_le : Real.log b ^ d.n ≤ Real.log T ^ d.n := pow_le_pow_left₀ hlb0 hlbT d.n
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hla0 _),
      abs_of_nonneg (pow_nonneg hlb0 _)]
    calc |d.c| * Real.log a ^ d.m * Real.log b ^ d.n * |FortyBoxGram.Native.htMoment w T d.q|
        ≤ |d.c| * Real.log T ^ d.m * Real.log T ^ d.n * (Ch * T * Real.log T ^ (d.q + 1)) := by
          refine mul_le_mul ?_ (hmom d.q hq3) (abs_nonneg _) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hm_le (abs_nonneg _)) hn_le
            (pow_nonneg hlb0 _) (by positivity)
      _ = |d.c| * Ch * T * Real.log T ^ (d.m + d.n + (d.q + 1)) := by
          rw [pow_add, pow_add]; ring
      _ ≤ |d.c| * Ch * T * Real.log T ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 h4) (by positivity)
  have hlist : ∀ s : List FortyBoxGram.Native.BrMon,
      (∀ d ∈ s, d ∈ FortyBoxGram.Native.brList) →
      |(s.map fun d => d.c * Real.log a ^ d.m * Real.log b ^ d.n *
          FortyBoxGram.Native.htMoment w T d.q).sum| ≤
        Lsum s * Ch * T * Real.log T ^ 4 := by
    intro s hs
    induction s with
    | nil => simp [Lsum]
    | cons d s ih =>
      simp only [List.map_cons, List.sum_cons, Lsum]
      refine (abs_add_le _ _).trans ?_
      have hd := hterm d (hs d List.mem_cons_self)
      have hs' := ih fun d' hd' => hs d' (List.mem_cons_of_mem _ hd')
      linarith [show (|d.c| + Lsum s) * Ch * T * Real.log T ^ 4 =
        |d.c| * Ch * T * Real.log T ^ 4 + Lsum s * Ch * T * Real.log T ^ 4 by ring]
  rw [FortyBoxGram.Native.Jint_list w hT0 a b]
  exact hlist FortyBoxGram.Native.brList fun d hd => hd

/-- Crude bound for `M2pred` in terms of the divisor-weighted `L¹` sum of `bcoef`. -/
theorem abs_M2pred_le (w : BHB.Weight) : ∃ C T₀ : ℝ, 0 ≤ C ∧
    ∀ (g : FortyBoxTrace.Family) {θ : ℝ}, θ ≤ 1 → ∀ T ≥ T₀,
      |FortyBoxTrace.BHB.M2.M2pred g w θ T| ≤
        C * (T * Real.log T ^ 3) * ((1 + Real.log T) ^ 2 *
          ∑ k ∈ BHB.Krange θ T,
            |FortyBoxTrace.BHB.bcoef g θ T k| * BHB.Arith.dtau 2 k / (k : ℝ)) := by
  obtain ⟨CJ, T₀, hCJ0, hCJ⟩ := abs_Jint_le w
  refine ⟨CJ, max T₀ 3, hCJ0, fun g {θ} hθ1 T hT => ?_⟩
  have hTT0 : T₀ ≤ T := (le_max_left T₀ 3).trans hT
  have hT3 : (3 : ℝ) ≤ T := (le_max_right T₀ 3).trans hT
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  rw [M2pred_def]
  calc |∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
          FortyBoxTrace.BHB.bcoef g θ T k₁ * FortyBoxTrace.BHB.bcoef g θ T k₂ *
            ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)) *
            BHB.M2.Jint w T (BHB.M2.aOf k₁ k₂) (BHB.M2.qOf k₁ k₂)|
      ≤ ∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
          |FortyBoxTrace.BHB.bcoef g θ T k₁ * FortyBoxTrace.BHB.bcoef g θ T k₂ *
            ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)) *
            BHB.M2.Jint w T (BHB.M2.aOf k₁ k₂) (BHB.M2.qOf k₁ k₂)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
          (CJ * T * Real.log T ^ 3 * (1 + Real.log T)) *
            (|FortyBoxTrace.BHB.bcoef g θ T k₁| * |FortyBoxTrace.BHB.bcoef g θ T k₂| *
              BHB.Arith.dtau 1 k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))) := by
        refine Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => ?_
        have hk₂1 : 1 ≤ k₂ := BHB.Red.one_le_of_mem_Krange hk₂
        have hp := BHB.M2.pairOK_of_mem hθ1 hT1 hk₁ hk₂
        have hJ := hCJ T hTT0 _ _ hp.ha hp.haT hp.hq hp.hqT
        have hJ' : |BHB.M2.Jint w T (BHB.M2.aOf k₁ k₂) (BHB.M2.qOf k₁ k₂)| ≤
            CJ * T * Real.log T ^ 3 * (1 + Real.log T) := by
          refine hJ.trans ?_
          have : CJ * T * Real.log T ^ 4 = CJ * T * Real.log T ^ 3 * Real.log T := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hgk : 0 ≤ (Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂) := by positivity
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hgk, BHB.Arith.dtau_one (by omega : k₂ ≠ 0)]
        calc |FortyBoxTrace.BHB.bcoef g θ T k₁| * |FortyBoxTrace.BHB.bcoef g θ T k₂| *
              ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)) *
              |BHB.M2.Jint w T (BHB.M2.aOf k₁ k₂) (BHB.M2.qOf k₁ k₂)|
            ≤ |FortyBoxTrace.BHB.bcoef g θ T k₁| * |FortyBoxTrace.BHB.bcoef g θ T k₂| *
              ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)) *
              (CJ * T * Real.log T ^ 3 * (1 + Real.log T)) :=
              mul_le_mul_of_nonneg_left hJ' (by positivity)
          _ = (CJ * T * Real.log T ^ 3 * (1 + Real.log T)) *
                (|FortyBoxTrace.BHB.bcoef g θ T k₁| * |FortyBoxTrace.BHB.bcoef g θ T k₂| *
                  1 * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))) := by ring
    _ = (CJ * T * Real.log T ^ 3 * (1 + Real.log T)) *
          ∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
            |FortyBoxTrace.BHB.bcoef g θ T k₁| * |FortyBoxTrace.BHB.bcoef g θ T k₂| *
              BHB.Arith.dtau 1 k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)) := by
        simp only [Finset.mul_sum]
    _ ≤ (CJ * T * Real.log T ^ 3 * (1 + Real.log T)) *
          ((1 + Real.log T) *
            ∑ k ∈ BHB.Krange θ T,
              |FortyBoxTrace.BHB.bcoef g θ T k| * BHB.Arith.dtau (1 * 2) k / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (pair_gcd_sum_le g hθ1 hT1 1) (by positivity)
    _ = CJ * (T * Real.log T ^ 3) * ((1 + Real.log T) ^ 2 *
          ∑ k ∈ BHB.Krange θ T,
            |FortyBoxTrace.BHB.bcoef g θ T k| * BHB.Arith.dtau 2 k / (k : ℝ)) := by
        rw [Nat.one_mul]; ring

/-! ### Crude bound on `MainP` -/

/-- Divisor-boundedness of `BHB.Acoef k₁ k₂` for `1 ≤ k₁, k₂ ≤ T`. -/
theorem DB_Acoef {T : ℝ} {k₁ k₂ : ℕ} (hk₁1 : 1 ≤ k₁) (hk₁T : (k₁ : ℝ) ≤ T)
    (hk₂1 : 1 ≤ k₂) (hk₂T : (k₂ : ℝ) ≤ T) :
    BHB.Arith.DB 6 (2 * (1 + Real.log T)) (BHB.Acoef k₁ k₂) := by
  have hG : ∀ i j : ℕ, i ≤ 2 → j ≤ 1 →
      BHB.Arith.DB 6 1 (BHB.Arith.dconv (BHB.Arith.lg 0)
        (BHB.Arith.dconv (BHB.Arith.lg i) (BHB.Arith.vm j))) := by
    intro i j hi hj
    have h := (BHB.Arith.DB_lg (by norm_num : 0 ≤ 2)).dconv
      ((BHB.Arith.DB_lg hi).dconv (BHB.Arith.DB_vm hj) zero_le_one zero_le_one)
      zero_le_one (by norm_num)
    exact h.mono (by norm_num) (by norm_num) (by norm_num)
  have hG1 := hG 2 0 le_rfl (by norm_num)
  have hG2 := hG 1 1 (by norm_num) le_rfl
  have hG3 := hG 1 0 (by norm_num) (by norm_num)
  have hfun : BHB.Acoef k₁ k₂ = fun M =>
      BHB.Arith.dconv (BHB.Arith.lg 0) (BHB.Arith.dconv (BHB.Arith.lg 2) (BHB.Arith.vm 0)) M +
      BHB.Arith.dconv (BHB.Arith.lg 0) (BHB.Arith.dconv (BHB.Arith.lg 1) (BHB.Arith.vm 1)) M +
      (Real.log k₁ - Real.log k₂) *
        BHB.Arith.dconv (BHB.Arith.lg 0) (BHB.Arith.dconv (BHB.Arith.lg 1) (BHB.Arith.vm 0)) M :=
    funext (BHB.Arith.Asm.Acoef_eq hk₁1 hk₂1)
  have h0 : BHB.Arith.DB 6 (1 + 1 + |Real.log k₁ - Real.log k₂| * 1) (BHB.Acoef k₁ k₂) := by
    rw [hfun]
    exact (hG1.add hG2).add (hG3.smul _)
  have hl10 : 0 ≤ Real.log k₁ := Real.log_natCast_nonneg k₁
  have hl20 : 0 ≤ Real.log k₂ := Real.log_natCast_nonneg k₂
  have hl1T : Real.log k₁ ≤ Real.log T := Real.log_le_log (by exact_mod_cast hk₁1) hk₁T
  have hl2T : Real.log k₂ ≤ Real.log T := Real.log_le_log (by exact_mod_cast hk₂1) hk₂T
  have habs : |Real.log k₁ - Real.log k₂| ≤ Real.log T := by
    rw [abs_sub_le_iff]; constructor <;> linarith
  exact h0.mono le_rfl (by linarith) (by positivity)

/-- `rmean` reduction without squarefree assumptions. -/
theorem rmean_mul_right_of_one_le {k₁ k₂ : ℕ} (hk₂ : 1 ≤ k₂) (M : ℕ) :
    BHB.rmean k₂ (M * k₁) = BHB.rmean (BHB.M2.qOf k₁ k₂) M := by
  have hg0 : 0 < Nat.gcd k₁ k₂ := Nat.gcd_pos_of_pos_right _ hk₂
  have hg1 : Nat.gcd k₁ k₂ ∣ k₁ := Nat.gcd_dvd_left _ _
  have hg2 : Nat.gcd k₁ k₂ ∣ k₂ := Nat.gcd_dvd_right _ _
  have hcop : Nat.Coprime (k₁ / Nat.gcd k₁ k₂) (k₂ / Nat.gcd k₁ k₂) :=
    Nat.coprime_div_gcd_div_gcd hg0
  have hgcd : Nat.gcd k₂ (M * k₁) = Nat.gcd k₁ k₂ * Nat.gcd (k₂ / Nat.gcd k₁ k₂) M := by
    have h := BHB.MT.TW.gcd_mul_aux (Nat.gcd k₁ k₂) hcop M
    rwa [Nat.mul_div_cancel' hg2, Nat.mul_div_cancel' hg1] at h
  unfold BHB.rmean BHB.M2.qOf
  rw [hgcd, ← Nat.div_div_eq_div_mul]

/-- Crude bound for `MainP` in terms of the divisor-weighted `L¹` sum of `bcoef`. -/
theorem norm_MainP_le (w : BHB.Weight) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : FortyBoxTrace.Family) {θ : ℝ}, θ < 1 / 2 → ∀ T : ℝ, 64 ≤ T →
      ‖FortyBoxTrace.BHB.MainP g w.h θ T‖ ≤
        C * (T * Real.log T ^ 3) * ((1 + Real.log T) ^ 20 *
          ∑ k ∈ BHB.Krange θ T,
            |FortyBoxTrace.BHB.bcoef g θ T k| * BHB.Arith.dtau 36 k / (k : ℝ)) := by
  obtain ⟨Ch, hCh0, hCh⟩ := w.h_decay' 14
  obtain ⟨Cdb, hCdb0, hCdb⟩ := BHB.Arith.DB.tsum_decay_le 6
  let C₁ : ℝ := 2 * Ch * Cdb * 2 * 2 ^ 12
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨2 * C₁, by positivity, fun g {θ} hθ' T hT => ?_⟩
  have hθ1 : θ ≤ 1 := by linarith
  have hT3 : (3 : ℝ) ≤ T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have hπ3 : 3 < Real.pi := Real.pi_gt_three
  have hπ4 : Real.pi < 4 := Real.pi_lt_four
  have hL1 : 1 ≤ Real.log T := BHB.Red.one_le_log_of_three_le hT3
  have hL0 : 0 ≤ Real.log T := by linarith
  have hHsym : ∀ x : ℝ, 0 ≤ x → |BHB.MT.Hsym w.h x| ≤ 2 * Ch / (1 + x) ^ 14 := by
    intro x hx
    unfold BHB.MT.Hsym
    have h1 := hCh x
    have h2 := hCh (-x)
    rw [abs_neg, abs_of_nonneg hx] at h2
    rw [abs_of_nonneg hx] at h1
    calc |w.h x + w.h (-x)| ≤ |w.h x| + |w.h (-x)| := abs_add_le _ _
      _ ≤ Ch / (1 + x) ^ 14 + Ch / (1 + x) ^ 14 := add_le_add h1 h2
      _ = 2 * Ch / (1 + x) ^ 14 := by ring
  have hinner : ∀ k₁ ∈ BHB.Krange θ T, ∀ k₂ ∈ BHB.Krange θ T,
      ‖∑' M : ℕ, (BHB.Acoef k₁ k₂ M : ℂ) *
          BHB.wmean w.h T ((M : ℝ) * k₁ / k₂) (BHB.rmean k₂ (M * k₁))‖ ≤
        C₁ * (1 + Real.log T) ^ 19 * BHB.Arith.dtau 18 k₂ *
          (T / ((BHB.M2.aOf k₁ k₂ : ℕ) : ℝ)) := by
    intro k₁ hk₁ k₂ hk₂
    have hk₁1 : 1 ≤ k₁ := BHB.Red.one_le_of_mem_Krange hk₁
    have hk₂1 : 1 ≤ k₂ := BHB.Red.one_le_of_mem_Krange hk₂
    have hk₁y : (k₁ : ℝ) ≤ T ^ θ := BHB.Red.le_of_mem_Krange hT0.le hk₁
    have hk₁_half : (k₁ : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
      hk₁y.trans (Real.rpow_le_rpow_of_exponent_le hT1 hθ'.le)
    have hk₁T : (k₁ : ℝ) ≤ T := by
      calc (k₁ : ℝ) ≤ T ^ θ := hk₁y
        _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hθ1
        _ = T := Real.rpow_one T
    have hk₂T : (k₂ : ℝ) ≤ T := by
      calc (k₂ : ℝ) ≤ T ^ θ := BHB.Red.le_of_mem_Krange hT0.le hk₂
        _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hθ1
        _ = T := Real.rpow_one T
    set a₁ : ℕ := BHB.M2.aOf k₁ k₂
    set q₂ : ℕ := BHB.M2.qOf k₁ k₂
    have hp := BHB.M2.pairOK_of_mem hθ1 hT1 hk₁ hk₂
    have ha₁1 : 1 ≤ a₁ := hp.ha
    have hq₂1 : 1 ≤ q₂ := hp.hq
    have ha₁_pos : (0 : ℝ) < a₁ := by exact_mod_cast ha₁1
    have hq₂_pos : (0 : ℝ) < q₂ := by exact_mod_cast hq₂1
    have ha₁_half : (a₁ : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
      (show (a₁ : ℝ) ≤ k₁ by exact_mod_cast BHB.M2.PS.aOf_le k₁ k₂).trans hk₁_half
    have h2pi_a₁ : 2 * Real.pi * (a₁ : ℝ) ≤ T := by
      have ha_sq : (a₁ : ℝ) ^ 2 ≤ T := by
        calc (a₁ : ℝ) ^ 2 ≤ (T ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ ha₁_pos.le ha₁_half 2
          _ = (T ^ (1 / 2 : ℝ)) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
          _ = T ^ ((1 / 2 : ℝ) * 2) := (Real.rpow_mul hT0.le _ _).symm
          _ = T := by norm_num
      have hsq : (2 * Real.pi * (a₁ : ℝ)) ^ 2 ≤ T ^ 2 := by
        have hpi2 : 4 * Real.pi ^ 2 ≤ 64 := by nlinarith
        calc (2 * Real.pi * (a₁ : ℝ)) ^ 2 = (4 * Real.pi ^ 2) * (a₁ : ℝ) ^ 2 := by ring
          _ ≤ 64 * T := mul_le_mul hpi2 ha_sq (sq_nonneg _) (by positivity)
          _ ≤ T * T := mul_le_mul_of_nonneg_right hT hT0.le
          _ = T ^ 2 := by ring
      nlinarith [mul_pos hπ0 ha₁_pos]
    have hDB := DB_Acoef hk₁1 hk₁T hk₂1 hk₂T
    let f : ℕ → ℝ := fun M =>
      BHB.Acoef k₁ k₂ M * BHB.MT.Hsym w.h (2 * Real.pi * ((M : ℝ) * a₁ / q₂) / T)
    have hrew : (fun M : ℕ => (BHB.Acoef k₁ k₂ M : ℂ) *
        BHB.wmean w.h T ((M : ℝ) * k₁ / k₂) (BHB.rmean k₂ (M * k₁))) =
        fun M : ℕ => ((f M * BHB.rmean q₂ M : ℝ) : ℂ) := by
      funext M
      have hdiv : (M : ℝ) * k₁ / k₂ = (M : ℝ) * a₁ / q₂ := by
        rw [mul_div_assoc, ← BHB.M2.aOf_div_qOf hk₁1 hk₂1, ← mul_div_assoc]
      rw [hdiv, rmean_mul_right_of_one_le hk₂1 M]
      dsimp only [f, q₂, BHB.wmean, BHB.MT.Hsym]
      push_cast
      ring
    rw [hrew, ← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs]
    have hf : Summable f := by
      let c : ℝ := 2 * Real.pi * a₁ / (q₂ * T)
      have hc : 0 < c := by positivity
      have hmaj := (hDB.summable_decay hc).mul_left (2 * Ch)
      refine Summable.of_norm_bounded hmaj fun M => ?_
      rw [Real.norm_eq_abs]
      have hcm0 : 0 ≤ c * M := by positivity
      have heq : 2 * Real.pi * ((M : ℝ) * a₁ / q₂) / T = c * M := by dsimp [c]; ring
      dsimp [f]
      rw [heq, abs_mul]
      have hH := (hHsym (c * M) hcm0).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 14)))
      calc |BHB.Acoef k₁ k₂ M| * |BHB.MT.Hsym w.h (c * M)|
          ≤ |BHB.Acoef k₁ k₂ M| * (2 * Ch / (1 + c * M) ^ 2) :=
            mul_le_mul_of_nonneg_left hH (abs_nonneg _)
        _ = 2 * Ch * (|BHB.Acoef k₁ k₂ M| / (1 + c * M) ^ 2) := by ring
    have hsplit := BHB.MT.tsum_gcd_split hq₂1
      (fun r => (ArithmeticFunction.moebius r : ℝ) / (Nat.totient r : ℝ)) hf
    change |∑' M : ℕ, f M * ((ArithmeticFunction.moebius (q₂ / Nat.gcd q₂ M) : ℝ) /
      (Nat.totient (q₂ / Nat.gcd q₂ M) : ℝ))| ≤ _
    rw [hsplit]
    have hl_bound : ∀ l ∈ q₂.divisors,
        |((ArithmeticFunction.moebius (q₂ / l) : ℝ) / (Nat.totient (q₂ / l) : ℝ)) *
          ∑' m : ℕ, if Nat.Coprime m (q₂ / l) then f (l * m) else 0| ≤
        (C₁ * (1 + Real.log T) ^ 19 * BHB.Arith.dtau 6 q₂ * (T / a₁)) *
          BHB.Arith.dtau 2 (q₂ / l) := by
      intro l hl
      have hl_dvd : l ∣ q₂ := Nat.dvd_of_mem_divisors hl
      have hl1 : 1 ≤ l := Nat.pos_of_mem_divisors hl
      have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
      have hlT : (l : ℝ) ≤ T :=
        (show (l : ℝ) ≤ q₂ by exact_mod_cast Nat.le_of_dvd hq₂1 hl_dvd).trans hp.hqT
      set r : ℕ := q₂ / l
      have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hq₂1 hl_dvd) hl1
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
      have hr1_real : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      have hq_eq : (q₂ : ℝ) = (r : ℝ) * l := by exact_mod_cast (Nat.div_mul_cancel hl_dvd).symm
      set X : ℝ := (r : ℝ) * T / (2 * Real.pi * a₁)
      have hX1 : 1 ≤ X := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact h2pi_a₁.trans (le_mul_of_one_le_left hT0.le hr1_real)
      have hX0 : 0 < X := by linarith
      have hX_le : X ≤ T * T := by
        have hrT : (r : ℝ) ≤ T :=
          (show (r : ℝ) ≤ q₂ by exact_mod_cast Nat.div_le_self q₂ l).trans hp.hqT
        have hden1 : 1 ≤ 2 * Real.pi * (a₁ : ℝ) := by
          nlinarith [show (1 : ℝ) ≤ a₁ by exact_mod_cast ha₁1]
        calc X ≤ (r : ℝ) * T / 1 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_one hden1
          _ = (r : ℝ) * T := div_one _
          _ ≤ T * T := mul_le_mul_of_nonneg_right hrT hT0.le
      have hlogX : 1 + Real.log X ≤ 2 * (1 + Real.log T) := by
        have h1 : Real.log X ≤ Real.log (T * T) := Real.log_le_log hX0 hX_le
        rw [Real.log_mul hT0.ne' hT0.ne'] at h1
        linarith
      let ard : ℕ → ℝ := BHB.Arith.rd (BHB.Acoef k₁ k₂) l r
      let Brd : ℝ := 2 * (1 + Real.log T) * ((1 + Real.log l) ^ 6 * BHB.Arith.dtau 6 l)
      have hBrd0 : 0 ≤ Brd :=
        mul_nonneg (by positivity)
          (mul_nonneg (pow_nonneg (BHB.Arith.one_add_log_natCast_nonneg l) 6)
            (BHB.Arith.dtau_nonneg 6 l))
      have hDB_rd : BHB.Arith.DB 6 Brd ard := hDB.rd (by positivity) hl1 r
      have hBrd_le : Brd ≤ 2 * (1 + Real.log T) ^ 7 * BHB.Arith.dtau 6 q₂ := by
        have hll : 1 + Real.log l ≤ 1 + Real.log T := by
          linarith [Real.log_le_log (by exact_mod_cast hl1 : (0 : ℝ) < l) hlT]
        have hpow : (1 + Real.log l) ^ 6 ≤ (1 + Real.log T) ^ 6 :=
          pow_le_pow_left₀ (BHB.Arith.one_add_log_natCast_nonneg l) hll 6
        have hdt : BHB.Arith.dtau 6 l ≤ BHB.Arith.dtau 6 q₂ :=
          BHB.Arith.dtau_dvd_le (by norm_num) hl_dvd (by omega)
        calc Brd ≤ 2 * (1 + Real.log T) * ((1 + Real.log T) ^ 6 * BHB.Arith.dtau 6 q₂) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hpow hdt (BHB.Arith.dtau_nonneg 6 l) (by positivity)) (by positivity)
          _ = 2 * (1 + Real.log T) ^ 7 * BHB.Arith.dtau 6 q₂ := by ring
      have hterm_eq : (fun m : ℕ => if Nat.Coprime m r then f (l * m) else 0) =
          fun m : ℕ => ard m * BHB.MT.Hsym w.h ((m : ℝ) / X) := by
        funext m
        have harg : 2 * Real.pi * (((l * m : ℕ) : ℝ) * a₁ / q₂) / T = (m : ℝ) / X := by
          rw [Nat.cast_mul, hq_eq]
          dsimp [X]
          field_simp
        dsimp [f, ard, BHB.Arith.rd]
        rw [harg]
        split_ifs <;> ring
      rw [hterm_eq]
      have hsum14 : Summable (fun m : ℕ => |ard m| / (1 + (m : ℝ) / X) ^ 14) := by
        have hs2 := hDB_rd.summable_decay (show 0 < 1 / X by positivity)
        refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hs2
        have heq : (1 / X) * (m : ℝ) = (m : ℝ) / X := one_div_mul_eq_div X m
        have hmX0 : 0 ≤ (m : ℝ) / X := by positivity
        rw [heq]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 14))
      have hpt_m : ∀ m : ℕ, |ard m * BHB.MT.Hsym w.h ((m : ℝ) / X)| ≤
          2 * Ch * (|ard m| / (1 + (m : ℝ) / X) ^ 14) := by
        intro m
        rw [abs_mul]
        calc |ard m| * |BHB.MT.Hsym w.h ((m : ℝ) / X)|
            ≤ |ard m| * (2 * Ch / (1 + (m : ℝ) / X) ^ 14) :=
              mul_le_mul_of_nonneg_left (hHsym _ (by positivity)) (abs_nonneg _)
          _ = 2 * Ch * (|ard m| / (1 + (m : ℝ) / X) ^ 14) := by ring
      have htsum_m : |∑' m : ℕ, ard m * BHB.MT.Hsym w.h ((m : ℝ) / X)| ≤
          C₁ * (1 + Real.log T) ^ 19 * BHB.Arith.dtau 6 q₂ * ((r : ℝ) * T / a₁) := by
        have hsum_ard : Summable (fun m : ℕ => ard m * BHB.MT.Hsym w.h ((m : ℝ) / X)) :=
          Summable.of_norm_bounded (hsum14.mul_left (2 * Ch)) fun m => by
            simpa only [Real.norm_eq_abs] using hpt_m m
        have h1 : |∑' m : ℕ, ard m * BHB.MT.Hsym w.h ((m : ℝ) / X)| ≤
            ∑' m : ℕ, |ard m * BHB.MT.Hsym w.h ((m : ℝ) / X)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_ard.norm
        have h2 : (∑' m : ℕ, |ard m * BHB.MT.Hsym w.h ((m : ℝ) / X)|) ≤
            2 * Ch * ∑' m : ℕ, |ard m| / (1 + (m : ℝ) / X) ^ 14 := by
          rw [← tsum_mul_left]
          exact Summable.tsum_le_tsum hpt_m hsum_ard.abs (hsum14.mul_left (2 * Ch))
        have h3 := hCdb Brd ard hBrd0 hDB_rd X hX1
        have hX_simp : X ≤ (r : ℝ) * T / a₁ := by
          dsimp [X]
          exact div_le_div_of_nonneg_left (by positivity) ha₁_pos
            (le_mul_of_one_le_left ha₁_pos.le (by linarith))
        have hlog12 : (1 + Real.log X) ^ 12 ≤ 2 ^ 12 * (1 + Real.log T) ^ 12 := by
          calc (1 + Real.log X) ^ 12 ≤ (2 * (1 + Real.log T)) ^ 12 :=
                pow_le_pow_left₀ (by linarith [Real.log_nonneg hX1]) hlogX 12
            _ = 2 ^ 12 * (1 + Real.log T) ^ 12 := by ring
        calc |∑' m : ℕ, ard m * BHB.MT.Hsym w.h ((m : ℝ) / X)|
            ≤ 2 * Ch * (Cdb * Brd * X * (1 + Real.log X) ^ 12) :=
              (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
          _ ≤ 2 * Ch * (Cdb * (2 * (1 + Real.log T) ^ 7 * BHB.Arith.dtau 6 q₂) *
                ((r : ℝ) * T / a₁) * (2 ^ 12 * (1 + Real.log T) ^ 12)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have p1 : Cdb * Brd ≤ Cdb * (2 * (1 + Real.log T) ^ 7 * BHB.Arith.dtau 6 q₂) :=
                mul_le_mul_of_nonneg_left hBrd_le hCdb0.le
              have p2 : Cdb * Brd * X ≤
                  Cdb * (2 * (1 + Real.log T) ^ 7 * BHB.Arith.dtau 6 q₂) * ((r : ℝ) * T / a₁) :=
                mul_le_mul p1 hX_simp hX0.le
                  (mul_nonneg hCdb0.le (mul_nonneg (by positivity) (BHB.Arith.dtau_nonneg 6 q₂)))
              exact mul_le_mul p2 hlog12 (pow_nonneg (by linarith [Real.log_nonneg hX1]) 12)
                (mul_nonneg
                  (mul_nonneg hCdb0.le (mul_nonneg (by positivity) (BHB.Arith.dtau_nonneg 6 q₂)))
                  (by positivity))
          _ = C₁ * (1 + Real.log T) ^ 19 * BHB.Arith.dtau 6 q₂ * ((r : ℝ) * T / a₁) := by
              dsimp [C₁]; ring
      have hφ : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.mpr hr1
      have hμ : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
      have hrm : |(ArithmeticFunction.moebius r : ℝ) / (Nat.totient r : ℝ)| ≤
          1 / (Nat.totient r : ℝ) := by
        rw [abs_div, abs_of_pos hφ]
        exact div_le_div_of_nonneg_right hμ hφ.le
      rw [abs_mul]
      calc |(ArithmeticFunction.moebius r : ℝ) / (Nat.totient r : ℝ)| *
            |∑' m : ℕ, ard m * BHB.MT.Hsym w.h ((m : ℝ) / X)|
          ≤ (1 / (Nat.totient r : ℝ)) *
              (C₁ * (1 + Real.log T) ^ 19 * BHB.Arith.dtau 6 q₂ * ((r : ℝ) * T / a₁)) :=
            mul_le_mul hrm htsum_m (abs_nonneg _) (by positivity)
        _ = (C₁ * (1 + Real.log T) ^ 19 * BHB.Arith.dtau 6 q₂ * (T / a₁)) *
              ((r : ℝ) / (Nat.totient r : ℝ)) := by ring
        _ ≤ (C₁ * (1 + Real.log T) ^ 19 * BHB.Arith.dtau 6 q₂ * (T / a₁)) *
              BHB.Arith.dtau 2 r :=
            mul_le_mul_of_nonneg_left (BHB.Arith.div_totient_le hr1)
              (mul_nonneg (mul_nonneg (mul_nonneg hC₁0 (by positivity))
                (BHB.Arith.dtau_nonneg 6 q₂)) (by positivity))
    calc |∑ l ∈ q₂.divisors,
            ((ArithmeticFunction.moebius (q₂ / l) : ℝ) / (Nat.totient (q₂ / l) : ℝ)) *
              ∑' m : ℕ, if Nat.Coprime m (q₂ / l) then f (l * m) else 0|
        ≤ ∑ l ∈ q₂.divisors,
            |((ArithmeticFunction.moebius (q₂ / l) : ℝ) / (Nat.totient (q₂ / l) : ℝ)) *
              ∑' m : ℕ, if Nat.Coprime m (q₂ / l) then f (l * m) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ q₂.divisors,
            (C₁ * (1 + Real.log T) ^ 19 * BHB.Arith.dtau 6 q₂ * (T / a₁)) *
              BHB.Arith.dtau 2 (q₂ / l) := Finset.sum_le_sum hl_bound
      _ = (C₁ * (1 + Real.log T) ^ 19 * BHB.Arith.dtau 6 q₂ * (T / a₁)) *
            BHB.Arith.dtau 3 q₂ := by
          rw [← Finset.mul_sum, Nat.sum_div_divisors q₂ (BHB.Arith.dtau 2),
            ← BHB.Arith.dtau_succ 2 q₂]
      _ = C₁ * (1 + Real.log T) ^ 19 * (BHB.Arith.dtau 6 q₂ * BHB.Arith.dtau 3 q₂) *
            (T / a₁) := by ring
      _ ≤ C₁ * (1 + Real.log T) ^ 19 * BHB.Arith.dtau 18 k₂ * (T / a₁) := by
          have hd18 : BHB.Arith.dtau 6 q₂ * BHB.Arith.dtau 3 q₂ ≤ BHB.Arith.dtau 18 k₂ :=
            (BHB.Arith.dtau_mul_dtau_le 6 3 q₂).trans
              (BHB.Arith.dtau_dvd_le (by norm_num)
                (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k₁ k₂)) (by omega))
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd18 (by positivity)) (by positivity)
  rw [MainP_def, norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num]
  have hsum_le : ‖∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
        ((FortyBoxTrace.BHB.bcoef g θ T k₁ * FortyBoxTrace.BHB.bcoef g θ T k₂ / k₂ : ℝ) : ℂ) *
          ∑' M : ℕ, (BHB.Acoef k₁ k₂ M : ℂ) *
            BHB.wmean w.h T ((M : ℝ) * k₁ / k₂) (BHB.rmean k₂ (M * k₁))‖ ≤
      (C₁ * T * (1 + Real.log T) ^ 19) *
        ∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
          |FortyBoxTrace.BHB.bcoef g θ T k₁| * |FortyBoxTrace.BHB.bcoef g θ T k₂| *
            BHB.Arith.dtau 18 k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k₁ hk₁ => (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k₂ hk₂ => ?_
    have hk₁1 : 1 ≤ k₁ := BHB.Red.one_le_of_mem_Krange hk₁
    have hk₂1 : 1 ≤ k₂ := BHB.Red.one_le_of_mem_Krange hk₂
    have hk₁0 : (k₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : k₁ ≠ 0)
    have hk₂_pos : (0 : ℝ) < k₂ := by exact_mod_cast hk₂1
    have hgcd0 : (Nat.gcd k₁ k₂ : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.gcd_pos_of_pos_left k₂ hk₁1).ne'
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hk₂_pos]
    calc |FortyBoxTrace.BHB.bcoef g θ T k₁| * |FortyBoxTrace.BHB.bcoef g θ T k₂| / (k₂ : ℝ) *
          ‖∑' M : ℕ, (BHB.Acoef k₁ k₂ M : ℂ) *
            BHB.wmean w.h T ((M : ℝ) * k₁ / k₂) (BHB.rmean k₂ (M * k₁))‖
        ≤ |FortyBoxTrace.BHB.bcoef g θ T k₁| * |FortyBoxTrace.BHB.bcoef g θ T k₂| / (k₂ : ℝ) *
            (C₁ * (1 + Real.log T) ^ 19 * BHB.Arith.dtau 18 k₂ *
              (T / ((BHB.M2.aOf k₁ k₂ : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hinner k₁ hk₁ k₂ hk₂) (by positivity)
      _ = (C₁ * T * (1 + Real.log T) ^ 19) *
            (|FortyBoxTrace.BHB.bcoef g θ T k₁| * |FortyBoxTrace.BHB.bcoef g θ T k₂| *
              BHB.Arith.dtau 18 k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))) := by
          rw [BHB.M2.PS.cast_aOf hk₁1 k₂]
          field_simp
  have hL3 : 1 ≤ Real.log T ^ 3 := one_le_pow₀ hL1
  have hT_le : T ≤ T * Real.log T ^ 3 := le_mul_of_one_le_right hT0.le hL3
  calc 2 * ‖∑ k₁ ∈ BHB.Krange θ T, ∑ k₂ ∈ BHB.Krange θ T,
          ((FortyBoxTrace.BHB.bcoef g θ T k₁ * FortyBoxTrace.BHB.bcoef g θ T k₂ / k₂ : ℝ) : ℂ) *
            ∑' M : ℕ, (BHB.Acoef k₁ k₂ M : ℂ) *
              BHB.wmean w.h T ((M : ℝ) * k₁ / k₂) (BHB.rmean k₂ (M * k₁))‖
      ≤ 2 * ((C₁ * T * (1 + Real.log T) ^ 19) *
          ((1 + Real.log T) *
            ∑ k ∈ BHB.Krange θ T,
              |FortyBoxTrace.BHB.bcoef g θ T k| * BHB.Arith.dtau (18 * 2) k / (k : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (hsum_le.trans ?_) zero_le_two
        exact mul_le_mul_of_nonneg_left (pair_gcd_sum_le g hθ1 hT1 18) (by positivity)
    _ = 2 * C₁ * T * ((1 + Real.log T) ^ 20 *
          ∑ k ∈ BHB.Krange θ T,
            |FortyBoxTrace.BHB.bcoef g θ T k| * BHB.Arith.dtau 36 k / (k : ℝ)) := by
        norm_num; ring
    _ ≤ 2 * C₁ * (T * Real.log T ^ 3) * ((1 + Real.log T) ^ 20 *
          ∑ k ∈ BHB.Krange θ T,
            |FortyBoxTrace.BHB.bcoef g θ T k| * BHB.Arith.dtau 36 k / (k : ℝ)) := by
        have hsum0 : 0 ≤ (1 + Real.log T) ^ 20 *
            ∑ k ∈ BHB.Krange θ T,
              |FortyBoxTrace.BHB.bcoef g θ T k| * BHB.Arith.dtau 36 k / (k : ℝ) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
            div_nonneg (mul_nonneg (abs_nonneg _) (BHB.Arith.dtau_nonneg 36 k))
              (Nat.cast_nonneg k))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hT_le (by positivity)) hsum0

/-! ### Vanishing second moment for small divisor-weighted families -/

/-- If a coefficient array of length below `1 / 2` is eventually bounded by one and its
divisor-weighted `L¹` sums `(1 + log T)^C ∑ |e_n| dtau_s(n) / n` tend to zero for all `C, s : ℕ`,
then the mean over the zeros of `‖ζ′(z) (∑ e_n n^{-z}) / log T‖²` tends to zero under RH. -/
theorem small_family_sq_zero (rh : RiemannHypothesis) (w : BHB.Weight) {θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1 / 2) (e : ℝ → ℕ → ℝ)
    (hb : ∀ᶠ T : ℝ in atTop, ∀ n ∈ BHB.Krange θ T, |e T n| ≤ 1)
    (hs : ∀ C s : ℕ, Tendsto (fun T : ℝ => (1 + Real.log T) ^ C *
      ∑ n ∈ BHB.Krange θ T, |e T n| * BHB.Arith.dtau s n / (n : ℝ)) atTop (𝓝 0)) :
    MomentLimit w.toHeightWeight (fun T z => ‖deriv riemannZeta z *
      (∑ n ∈ BHB.Krange θ T, ((e T n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) / (Real.log T : ℂ)‖ ^ 2) 0 := by
  have hθ1 : θ ≤ 1 := by linarith
  obtain ⟨CM, TM, hCM0, hCM⟩ := abs_M2pred_le w
  obtain ⟨CP, hCP0, hCP⟩ := norm_MainP_le w
  have hm2 : ∀ η > 0, ∀ᶠ T : ℝ in atTop,
      |FortyBoxTrace.BHB.M2.M2pred (clampFamily e) w θ T| ≤ η * T * Real.log T ^ 3 := by
    intro η hη
    have hsm := (Metric.tendsto_nhds.mp (hs 2 2)) (η / (CM + 1)) (by positivity)
    filter_upwards [hsm, eventually_ge_atTop TM, eventually_ge_atTop (3 : ℝ)] with T hT hTM hT3
    have hT0 : 0 < T := by linarith
    have hL1 : 1 ≤ Real.log T := BHB.Red.one_le_log_of_three_le hT3
    have hL0 : 0 ≤ Real.log T := by linarith
    have hsum0 : 0 ≤ (1 + Real.log T) ^ 2 *
        ∑ n ∈ BHB.Krange θ T, |e T n| * BHB.Arith.dtau 2 n / (n : ℝ) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ =>
        div_nonneg (mul_nonneg (abs_nonneg _) (BHB.Arith.dtau_nonneg 2 n)) (Nat.cast_nonneg n))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum0] at hT
    have hle : (1 + Real.log T) ^ 2 *
        ∑ k ∈ BHB.Krange θ T,
          |FortyBoxTrace.BHB.bcoef (clampFamily e) θ T k| * BHB.Arith.dtau 2 k / (k : ℝ) ≤
        (1 + Real.log T) ^ 2 *
        ∑ n ∈ BHB.Krange θ T, |e T n| * BHB.Arith.dtau 2 n / (n : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (abs_clamp_le e θ T k) (BHB.Arith.dtau_nonneg 2 k))
          (Nat.cast_nonneg k)) (by positivity)
    calc |FortyBoxTrace.BHB.M2.M2pred (clampFamily e) w θ T|
        ≤ CM * (T * Real.log T ^ 3) * ((1 + Real.log T) ^ 2 *
            ∑ k ∈ BHB.Krange θ T,
              |FortyBoxTrace.BHB.bcoef (clampFamily e) θ T k| * BHB.Arith.dtau 2 k / (k : ℝ)) :=
          hCM (clampFamily e) hθ1 T hTM
      _ ≤ CM * (T * Real.log T ^ 3) * (η / (CM + 1)) :=
          mul_le_mul_of_nonneg_left (hle.trans hT.le) (by positivity)
      _ = (CM / (CM + 1)) * (η * (T * Real.log T ^ 3)) := by field_simp
      _ ≤ 1 * (η * (T * Real.log T ^ 3)) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = η * T * Real.log T ^ 3 := by ring
  have hmp : ∀ η > 0, ∀ᶠ T : ℝ in atTop,
      ‖FortyBoxTrace.BHB.MainP (clampFamily e) w.h θ T‖ ≤ η * T * Real.log T ^ 3 := by
    intro η hη
    have hsm := (Metric.tendsto_nhds.mp (hs 20 36)) (η / (CP + 1)) (by positivity)
    filter_upwards [hsm, eventually_ge_atTop (64 : ℝ)] with T hT hT64
    have hT0 : 0 < T := by linarith
    have hL1 : 1 ≤ Real.log T := BHB.Red.one_le_log_of_three_le (by linarith)
    have hL0 : 0 ≤ Real.log T := by linarith
    have hsum0 : 0 ≤ (1 + Real.log T) ^ 20 *
        ∑ n ∈ BHB.Krange θ T, |e T n| * BHB.Arith.dtau 36 n / (n : ℝ) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ =>
        div_nonneg (mul_nonneg (abs_nonneg _) (BHB.Arith.dtau_nonneg 36 n)) (Nat.cast_nonneg n))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum0] at hT
    have hle : (1 + Real.log T) ^ 20 *
        ∑ k ∈ BHB.Krange θ T,
          |FortyBoxTrace.BHB.bcoef (clampFamily e) θ T k| * BHB.Arith.dtau 36 k / (k : ℝ) ≤
        (1 + Real.log T) ^ 20 *
        ∑ n ∈ BHB.Krange θ T, |e T n| * BHB.Arith.dtau 36 n / (n : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (abs_clamp_le e θ T k) (BHB.Arith.dtau_nonneg 36 k))
          (Nat.cast_nonneg k)) (by positivity)
    calc ‖FortyBoxTrace.BHB.MainP (clampFamily e) w.h θ T‖
        ≤ CP * (T * Real.log T ^ 3) * ((1 + Real.log T) ^ 20 *
            ∑ k ∈ BHB.Krange θ T,
              |FortyBoxTrace.BHB.bcoef (clampFamily e) θ T k| * BHB.Arith.dtau 36 k / (k : ℝ)) :=
          hCP (clampFamily e) hθ' T hT64
      _ ≤ CP * (T * Real.log T ^ 3) * (η / (CP + 1)) :=
          mul_le_mul_of_nonneg_left (hle.trans hT.le) (by positivity)
      _ = (CP / (CP + 1)) * (η * (T * Real.log T ^ 3)) := by field_simp
      _ ≤ 1 * (η * (T * Real.log T ^ 3)) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = η * T * Real.log T ^ 3 := by ring
  have h0 := second_moment_zero rh w (clampFamily e) hθ hθ' hm2 hmp
  refine WPD.DeltaAux.momentLimit_congr_ev ?_ h0
  filter_upwards [hb] with T hT z
  unfold secondField FortyBoxTrace.BHB.Bmol
  have e1 : ∀ n ∈ BHB.Krange θ T, FortyBoxTrace.BHB.bcoef (clampFamily e) θ T n = e T n := by
    intro n hn
    change (if |e T n| ≤ 1 then e T n else 0) = e T n
    simp [hT n hn]
  rw [Finset.sum_congr rfl fun n hn => by rw [e1 n hn]]

#print axioms small_family_sq_zero
end Frontier580
end
