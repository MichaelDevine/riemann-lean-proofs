/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Closed form of `tripleValue` for the kernels of two one-letter words: the rational
   `pptDetPair H n a b` (taper power `n + 1`, cut `ψ H`, conjugated channel `a`, forward channel
   `b`). Ingredients: the channel moments `cm`, the corner sums `truncH` (the conjugated letter
   inside the detector), the free-prime integral `∫_0^θ P_θ(s + t) dt`, and the diagonal moment
   `∫ ch_a ch_b · position` (zero unless the two channels share a bin). -/
import ShortTripleAssembly
noncomputable section
open MeasureTheory Filter Topology Distinct67 Polynomial FortyBoxMarked FortyBoxMarked.Mixed
open FrontierWords
open FrontierMixedTable (cm)
open scoped BigOperators
namespace FrontierCubature
open Frontier580
set_option maxRecDepth 100000

/-! ### One-letter integrals -/

theorem word1_one (a : ℕ) :
    ∫ x in Set.Ici (0 : Fin 1 → ℝ), cells (psi:ℝ) ![a] x = (cm a 0 : ℝ) := by
  have h := int_cells ![a] (fun _ => (1:ℝ)) continuous_const
  simp only [mul_one] at h
  rw [h]
  have e : (fun _ : Fin 1 → ℝ => (1:ℝ)) = mon (fun _ => 0) := by
    funext v; rw [mon_zero]
  rw [e, rect_mon]
  simp [spectators]

theorem word1_shift (a : ℕ) :
    ∫ x in Set.Ici (0 : Fin 1 → ℝ), cells (psi:ℝ) ![a] x * (x 0 - 1) =
      (psi:ℝ) * (cm a 1 : ℝ) - (cm a 0 : ℝ) := by
  rw [int_cells ![a] (fun x => x 0 - 1) (by fun_prop)]
  have e : (fun v : Fin 1 → ℝ => (psi:ℝ) * v 0 - 1) =
      fun v => (psi:ℝ) * mon (e1 0) v + -1 * mon (fun _ => 0) v := by
    funext v; rw [mon_e1, mon_zero]; ring
  rw [e, rectangle_add ![a] (fun v => (psi:ℝ) * mon (e1 0) v)
    (fun v => -1 * mon (fun _ => 0) v) (continuous_const.mul (mon_cont _))
    (continuous_const.mul (mon_cont _)), rectangle_scale, rectangle_scale, rect_mon, rect_mon]
  simp [spectators, e1]
  ring

theorem word1_half_sq (b : ℕ) :
    ∫ x in Set.Ici (0 : Fin 1 → ℝ), cells (psi:ℝ) ![b] x * (x 0 ^ 2 / 2) =
      (psi:ℝ) ^ 2 / 2 * (cm b 2 : ℝ) := by
  rw [int_cells ![b] (fun x => x 0 ^ 2 / 2) (by fun_prop)]
  have e : (fun v : Fin 1 → ℝ => ((psi:ℝ) * v 0) ^ 2 / 2) =
      fun v => (psi:ℝ) ^ 2 / 2 * mon (e11 0) v := by
    funext v; rw [mon_e11]; ring
  rw [e, rectangle_scale, rect_mon]
  simp [spectators, e11]

/-! ### The clipped taper against a channel -/

theorem Pc_scaled {H : ℝ} (hH : 0 < H) (j : ℕ) (hj : 0 < j) (v : Fin 1 → ℝ) (hv : 0 ≤ v 0) :
    WPD.MMAux.Pc (X ^ j) ((psi:ℝ) * H) ((psi:ℝ) * v 0) = capH H (fun _ => true) j v := by
  have hp : (0:ℝ) < (psi:ℝ) := by norm_num [psi]
  have hact : active (fun _ : Fin 1 => true) v = v 0 := by simp [active]
  unfold WPD.MMAux.Pc capH ramp
  rw [hact, max_eq_left (mul_nonneg hp.le hv), Polynomial.eval_pow, Polynomial.eval_X]
  by_cases h : v 0 ≤ H
  · rw [min_eq_left (mul_le_mul_of_nonneg_left h hp.le), max_eq_left (sub_nonneg.mpr h),
      ← mul_pow]
    congr 1
    field_simp
  · rw [min_eq_right (mul_le_mul_of_nonneg_left (le_of_not_ge h) hp.le),
      max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), div_self (mul_pos hp hH).ne', sub_self,
      zero_pow hj.ne', mul_zero]

theorem word1_taper (H : ℚ) (hH : 0 < H) (a : ℕ) (j : ℕ) (hj : 0 < j) :
    ∫ x in Set.Ici (0 : Fin 1 → ℝ),
        cells (psi:ℝ) ![a] x * WPD.MMAux.Pc (X ^ j) ((psi:ℝ) * (H:ℝ)) (x 0) =
      ((truncH H [(a, 0)] j : ℚ) : ℝ) := by
  have hH' : (0:ℝ) < (H:ℝ) := by exact_mod_cast hH
  rw [int_cells ![a] (fun x => WPD.MMAux.Pc (X ^ j) ((psi:ℝ) * (H:ℝ)) (x 0))
    ((WPD.MMAux.Pc_continuous _ _).comp (continuous_apply 0))]
  rw [rectangle_nonnegative ![a] _
    (fun t => mon (fun _ => 0) t * capH (H:ℝ) (fun _ => true) j t) (fun t ht => by
      rw [mon_zero, one_mul]
      exact Pc_scaled hH' j hj t (ht 0))]
  rw [atomH H hH ![a] (fun _ => 0) (fun _ => true) j hj (fun _ _ => rfl)]
  simp [spectators, selected]

/-! ### The free-prime integral -/

theorem integral_Pc_tail (n : ℕ) {θ s : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s) :
    ∫ t in (0:ℝ)..θ, WPD.MMAux.Pc (X ^ (n + 1)) θ (s + t) =
      θ / ((n:ℝ) + 2) * (max (θ - s) 0 / θ) ^ (n + 2) := by
  have hP : Polynomial.eval 0 (X ^ (n + 1) : Polynomial ℝ) = 0 := by simp
  have hcont := WPD.MMAux.Pc_shift_continuous (X ^ (n + 1)) θ s
  by_cases hsθ : s ≤ θ
  · have hr : 0 ≤ θ - s := sub_nonneg.mpr hsθ
    have hrθ : θ - s ≤ θ := by linarith
    rw [max_eq_left hr,
      ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (θ - s))
        (hcont.intervalIntegrable (θ - s) θ)]
    have h2 : ∫ t in (θ - s)..θ, WPD.MMAux.Pc (X ^ (n + 1)) θ (s + t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun t ht => ?_),
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le hrθ] at ht
      exact WPD.MMAux.Pc_eq_zero hP hθ (by linarith [ht.1])
    have e : ∀ t ∈ Set.uIcc 0 (θ - s), WPD.MMAux.Pc (X ^ (n + 1)) θ (s + t) =
        (θ⁻¹) ^ (n + 1) * ((θ - s - t) ^ (n + 1) * t ^ 0) := by
      intro t ht
      rw [Set.uIcc_of_le hr] at ht
      unfold WPD.MMAux.Pc
      rw [max_eq_left (by linarith [ht.1]), min_eq_left (by linarith [ht.2]),
        Polynomial.eval_pow, Polynomial.eval_X, pow_zero, mul_one, ← mul_pow]
      congr 1
      field_simp
      ring
    have hfac : ((n + 1 + 1).factorial : ℝ) = ((n:ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (n + 1)]
      push_cast
      ring
    have hf0 : ((n + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hn2 : ((n:ℝ) + 2) ≠ 0 := by positivity
    have hθn : θ ^ (n + 1) ≠ 0 := pow_ne_zero _ hθ.ne'
    rw [h2, add_zero, intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
      FortyBoxMixedMoments.beta_integral 0 (n + 1) (θ - s),
      show 0 + (n + 1) + 1 = n + 1 + 1 by omega, hfac, inv_pow, div_pow,
      show n + 2 = n + 1 + 1 by omega, pow_succ θ (n + 1)]
    simp only [Nat.factorial_zero, one_mul]
    field_simp
  · have hgt : θ < s := not_le.mp hsθ
    rw [max_eq_right (by linarith), zero_div, zero_pow (by omega), mul_zero,
      intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun t ht => ?_),
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hθ.le] at ht
    exact WPD.MMAux.Pc_eq_zero hP hθ (by linarith [ht.1])

theorem cells_one (a : ℕ) (u : Fin 1 → ℝ) :
    cells (psi:ℝ) ![a] u = FrontierCubature.scaled (psi:ℝ) a (u 0) := by
  simp [cells]

theorem cells_one_neg (a : ℕ) (u : Fin 1 → ℝ) (hu : u 0 < 0) : cells (psi:ℝ) ![a] u = 0 := by
  have hp : (0:ℝ) < (psi:ℝ) := by norm_num [psi]
  rw [cells_one]
  unfold FrontierCubature.scaled taper
  have hnot : u 0 / (psi:ℝ) ∉ Set.Ico (left a) (right a) := by
    intro h
    have h1 : 0 ≤ left a := by unfold left; positivity
    have h2 : u 0 / (psi:ℝ) < 0 := div_neg_of_neg_of_pos hu hp
    linarith [h.1]
  rw [Set.indicator_of_notMem hnot, mul_zero]

theorem append_zero (u v : Fin 1 → ℝ) : (Fin.append u v) (0 : Fin (1 + 1)) = u 0 :=
  Fin.append_left u v 0

theorem append_one (u v : Fin 1 → ℝ) : (Fin.append u v) (1 : Fin (1 + 1)) = v 0 :=
  Fin.append_right u v 0

/-- The two-variable integral of the term with the conjugated prime inside the mollifier. -/
theorem pairKernel_integral (H : ℚ) (hH : 0 < H) (n a : ℕ) (hva : valid [a] = true) :
    ∫ x in Set.Ici (0 : Fin 2 → ℝ),
        pairKernel n ((psi:ℝ) * (H:ℝ)) (fun u => cells (psi:ℝ) ![a] u) x =
      (psi:ℝ) * (H:ℝ) / ((n:ℝ) + 2) * ((truncH H [(a, 0)] (n + 2) : ℚ) : ℝ) := by
  have hp : (0:ℝ) < (psi:ℝ) := by norm_num [psi]
  have hH' : (0:ℝ) < (H:ℝ) := by exact_mod_cast hH
  have hP : Polynomial.eval 0 (X ^ (n + 1) : Polynomial ℝ) = 0 := by simp
  set θ : ℝ := (psi:ℝ) * (H:ℝ) with hθdef
  have hθ : 0 < θ := mul_pos hp hH'
  set Kw : (Fin 1 → ℝ) → ℝ := fun u => cells (psi:ℝ) ![a] u with hKwdef
  have hKreg : FnRegular Kw := by
    have reg := WPB.word_kern_dilate_regular (psi:ℝ) hp _ (admissible_valid hva).1
    have := reg.reg 1
    rwa [kern1_eq] at this
  have hKsupp : ∀ u, Kw u ≠ 0 → ∑ i, u i ≤ (psi:ℝ) * right a := by
    intro u hu
    refine kern1_support a u ?_
    rw [kern1_eq]
    exact hu
  obtain ⟨hreg, hsupp⟩ := pairKernel_regular n hθ hKreg hKsupp
  obtain ⟨C, hC⟩ := hreg.bdd
  -- from the orthant to the whole space
  have hzero : ∀ x : Fin 2 → ℝ, x ∉ Set.Ici (0 : Fin 2 → ℝ) → pairKernel n θ Kw x = 0 := by
    intro x hx
    by_contra hne
    exact hx (fun i => (hsupp x hne i).1)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hInt : Integrable (pairKernel n θ Kw) := by
    have h1 : IntegrableOn (pairKernel n θ Kw) (Set.Ici (0 : Fin 2 → ℝ)) :=
      integrableOn_Ici_of_bdd hreg.meas.aestronglyMeasurable (fun x _ => hC x) hsupp
    refine (integrableOn_iff_integrable_of_support_subset ?_).mp h1
    intro x hx
    by_contra hnot
    exact hx (hzero x hnot)
  rw [(WPD.MMAux.integral_append (d := 1) (r := 1) (F := pairKernel n θ Kw) hInt).2]
  -- the inner integral
  have hinner : ∀ u : Fin 1 → ℝ, ∫ v : Fin 1 → ℝ, pairKernel n θ Kw (Fin.append u v) =
      cells (psi:ℝ) ![a] u * (θ / ((n:ℝ) + 2) * (max (θ - u 0) 0 / θ) ^ (n + 2)) := by
    intro u
    have hKu : Kw (fun _ => u 0) = cells (psi:ℝ) ![a] u := by
      rw [hKwdef]
      simp only []
      congr 1
      funext i
      rw [Fin.eq_zero i]
    have e1 : (fun v : Fin 1 → ℝ => pairKernel n θ Kw (Fin.append u v)) =
        fun v => cells (psi:ℝ) ![a] u *
          (WPD.MMAux.ind (v 0) * WPD.MMAux.Pc (X ^ (n + 1)) θ (u 0 + v 0)) := by
      funext v
      unfold pairKernel
      rw [append_zero, append_one, hKu]
      ring
    rw [e1, integral_const_mul]
    by_cases hK0 : cells (psi:ℝ) ![a] u = 0
    · rw [hK0, zero_mul, zero_mul]
    · have hu0 : 0 ≤ u 0 := by
        by_contra hneg
        exact hK0 (cells_one_neg a u (not_le.mp hneg))
      congr 1
      rw [WPD.MMAux.integral_fin1
        (fun v : Fin 1 → ℝ => WPD.MMAux.ind (v 0) * WPD.MMAux.Pc (X ^ (n + 1)) θ (u 0 + v 0))]
      rw [WPD.MMAux.integral_ind_mul hθ.le
        (fun t ht => WPD.MMAux.Pc_eq_zero hP hθ (by linarith)), integral_Pc_tail n hθ hu0]
  simp_rw [hinner]
  -- the outer integral
  have hF : Continuous (fun u : Fin 1 → ℝ => θ / ((n:ℝ) + 2) * (max (θ - u 0) 0 / θ) ^ (n + 2)) := by
    fun_prop
  rw [product_dilate hp ![a] _ hF]
  have e2 : (fun v : Fin 1 → ℝ => θ / ((n:ℝ) + 2) * (max (θ - (psi:ℝ) * v 0) 0 / θ) ^ (n + 2)) =
      fun v => θ / ((n:ℝ) + 2) * (mon (fun _ => 0) v * capH (H:ℝ) (fun _ => true) (n + 2) v) := by
    funext v
    have hact : active (fun _ : Fin 1 => true) v = v 0 := by simp [active]
    rw [mon_zero, one_mul]
    unfold capH ramp
    rw [hact, ← mul_pow]
    congr 2
    rw [hθdef]
    by_cases h : v 0 ≤ (H:ℝ)
    · rw [max_eq_left (sub_nonneg.mpr h),
        max_eq_left (by nlinarith [mul_le_mul_of_nonneg_left h hp.le])]
      field_simp
    · have h' : (H:ℝ) ≤ v 0 := le_of_not_ge h
      rw [max_eq_right (sub_nonpos.mpr h'),
        max_eq_right (by nlinarith [mul_le_mul_of_nonneg_left h' hp.le])]
      simp
  rw [e2, rectangle_scale, atomH H hH ![a] (fun _ => 0) (fun _ => true) (n + 2) (by omega)
    (fun _ _ => rfl)]
  simp [spectators, selected]

/-! ### The diagonal moment -/

/-- The moment `∫ ch_a ch_b · position` of two channels: zero unless they share a bin. -/
def diagMoment (a b : ℕ) : ℚ :=
  if a / 2 = b / 2 then
    (if a % 2 = 0 then cm b 1 else if b % 2 = 0 then cm a 1
      else 10 * cm a 2 - (((a / 2 : ℕ) : ℚ) + center (a / 2)) * cm a 1)
  else 0

theorem diag_integral (a b : ℕ) :
    ∫ x in Set.Ici (0 : Fin 1 → ℝ), cells (psi:ℝ) ![a] x * (x 0 * cells (psi:ℝ) ![b] x) =
      (diagMoment a b : ℝ) := by
  have hp : (0:ℝ) < (psi:ℝ) := by norm_num [psi]
  rw [full_of_orthant ![a] (fun x => x 0 * cells (psi:ℝ) ![b] x),
    WPD.MMAux.integral_fin1 (fun x : Fin 1 → ℝ => cells (psi:ℝ) ![a] x * (x 0 * cells (psi:ℝ) ![b] x))]
  have e : (fun t : ℝ => cells (psi:ℝ) ![a] (fun _ => t) *
      ((fun _ : Fin 1 => t) 0 * cells (psi:ℝ) ![b] (fun _ => t))) =
      fun t => FrontierCubature.scaled (psi:ℝ) a t * (t * FrontierCubature.scaled (psi:ℝ) b t) := by
    funext t
    simp [cells]
  rw [e, scalar_dilate hp a (fun t => t * FrontierCubature.scaled (psi:ℝ) b t)]
  have e2 : ∀ t : ℝ, (psi:ℝ) * t * FrontierCubature.scaled (psi:ℝ) b ((psi:ℝ) * t) =
      t * taper b t := by
    intro t
    unfold FrontierCubature.scaled
    rw [mul_div_cancel_left₀ t hp.ne']
    field_simp
  simp_rw [e2]
  have hle : left a ≤ right a := by unfold left right; linarith
  by_cases hbin : a / 2 = b / 2
  · have hl : left b = left a := by unfold left; rw [hbin]
    have hr : right b = right a := by unfold right; rw [hbin]
    have h1 : ∫ t in left a..right a, affine a t * (t * taper b t) =
        ∫ t in left a..right a, affine a t * (t * affine b t) := by
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hmem : t ∈ Set.Ico (left b) (right b) := by
        rw [hl, hr]; exact ⟨ht.1.le, ht.2⟩
      simp only [taper, Set.indicator_of_mem hmem]
    rw [h1]
    unfold diagMoment
    rw [if_pos hbin]
    by_cases ha : a % 2 = 0
    · rw [if_pos ha]
      have e3 : ∀ t, affine a t * (t * affine b t) = affine b t * t ^ 1 := by
        intro t
        unfold affine
        rw [if_pos ha]
        ring
      simp_rw [e3]
      rw [← hl, ← hr, cm_integral]
    · rw [if_neg ha]
      by_cases hb : b % 2 = 0
      · rw [if_pos hb]
        have e3 : ∀ t, affine a t * (t * affine b t) = affine a t * t ^ 1 := by
          intro t
          have : affine b t = 1 := by unfold affine; rw [if_pos hb]
          rw [this]
          ring
        simp_rw [e3]
        rw [cm_integral]
      · rw [if_neg hb]
        have hab : a = b := by omega
        subst hab
        have haff : ∀ t, affine a t = 10 * t - ((a / 2 : ℕ) : ℝ) - (center (a / 2) : ℝ) := by
          intro t
          unfold affine
          rw [if_neg ha]
        have e3 : ∀ t, affine a t * (t * affine a t) =
            10 * (affine a t * t ^ 2) -
              (((a / 2 : ℕ) : ℝ) + (center (a / 2) : ℝ)) * (affine a t * t ^ 1) := by
          intro t
          have h := haff t
          calc affine a t * (t * affine a t)
              = affine a t * (t * (10 * t - ((a / 2 : ℕ) : ℝ) - (center (a / 2) : ℝ))) := by
                rw [← h]
            _ = _ := by ring
        simp_rw [e3]
        have hc2 : Continuous (fun t : ℝ => 10 * (affine a t * t ^ 2)) :=
          continuous_const.mul ((affine_continuous a).mul (continuous_pow 2))
        have hc1 : Continuous (fun t : ℝ =>
            (((a / 2 : ℕ) : ℝ) + (center (a / 2) : ℝ)) * (affine a t * t ^ 1)) :=
          continuous_const.mul ((affine_continuous a).mul (continuous_pow 1))
        rw [intervalIntegral.integral_sub (hc2.intervalIntegrable _ _)
          (hc1.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, cm_integral, cm_integral]
        push_cast
        ring
  · unfold diagMoment
    rw [if_neg hbin, Rat.cast_zero, intervalIntegral.integral_of_le hle,
      integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0:ℝ)) (fun t ht => ?_)]
    · simp
    · have hnot : t ∉ Set.Ico (left b) (right b) := by
        intro hmem
        have ht1 := ht.1
        have ht2 := ht.2
        have hm1 := hmem.1
        have hm2 := hmem.2
        unfold left at ht1 hm1
        unfold right at ht2 hm2
        have h1 : ((a / 2 : ℕ) : ℝ) < ((b / 2 : ℕ) : ℝ) + 1 := by linarith
        have h2 : ((b / 2 : ℕ) : ℝ) < ((a / 2 : ℕ) : ℝ) + 1 := by linarith
        have h1' : a / 2 < b / 2 + 1 := by exact_mod_cast h1
        have h2' : b / 2 < a / 2 + 1 := by exact_mod_cast h2
        omega
      simp only [taper, Set.indicator_of_notMem hnot, mul_zero]

/-! ### The rational value -/

/-- The rational limit of the mean of `Re (d · conj A_a · A_b)`: detector of taper power `n + 1`
at the cut `ψ H`, conjugated channel `a`, forward channel `b`. -/
def pptDetPair (H : ℚ) (n a b : ℕ) : ℚ :=
  diagMoment a b * shortMixedWord H n [] +
    ((psi * cm a 1 - cm a 0) + truncH H [(a, 0)] (n + 1) +
        cm a 0 * (-(psi * H / ((n:ℚ) + 2))) +
        psi * H / ((n:ℚ) + 2) * truncH H [(a, 0)] (n + 2)) * (psi * cm b 1) +
    (cm a 0 - truncH H [(a, 0)] (n + 1)) * (psi ^ 2 / 2 * cm b 2)

theorem tripleValue_word (H : ℚ) (hH : 0 < H) (n a b : ℕ) (hva : valid [a] = true) :
    tripleValue n ((psi:ℝ) * (H:ℝ)) (((word [b]).kern.dilate (psi:ℝ)).f 1)
        (((word [a]).kern.dilate (psi:ℝ)).f 1) ((shortMixedWord H n [] : ℚ) : ℝ) =
      ((pptDetPair H n a b : ℚ) : ℝ) := by
  unfold tripleValue
  simp only [kern1_eq]
  rw [diag_integral, word1_shift, word1_taper H hH a (n + 1) (by omega), word1_one,
    pairKernel_integral H hH n a hva, word1_lin, word1_half_sq]
  unfold pptDetPair
  push_cast
  ring

#print axioms pairKernel_integral
#print axioms diag_integral
#print axioms tripleValue_word
end FrontierCubature
end
