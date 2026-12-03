/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer028
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_LowBand_Defs

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

def bcoefP (P : ℝ → ℝ) (θ T : ℝ) (k : ℕ) : ℝ :=
  (ArithmeticFunction.moebius k : ℝ) * P (Real.log (ymol θ T / k) / Real.log (ymol θ T))

def BmolP (P : ℝ → ℝ) (θ T : ℝ) (s : ℂ) : ℂ :=
  ∑ k ∈ Krange θ T, (bcoefP P θ T k : ℂ) * (k : ℂ) ^ (-s)

def primeSet (s₀ T : ℝ) : Finset ℕ := (Krange s₀ T).filter Nat.Prime

def vcoef (f : ℝ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  Real.log n / Real.log T * f (Real.log n / Real.log T)

def primePoly (f : ℝ → ℝ) (s₀ T : ℝ) (s : ℂ) : ℂ :=
  ∑ p ∈ primeSet s₀ T, (vcoef f T p : ℂ) * (p : ℂ) ^ (-s)

def ptaper (P : ℝ → ℝ) (θ t : ℝ) : ℝ := P (1 - t / θ)

structure Data where
  P : ℝ → ℝ
  f : ℝ → ℝ
  θ : ℝ
  s₀ : ℝ
  hP : ContDiff ℝ 1 P
  hf : ContDiff ℝ 1 f
  hθ : 0 < θ
  hθ' : θ < 1 / 2
  hs : 0 < s₀
  hs' : s₀ < 1 / 2

namespace Data
variable (D : Data)

def θs : ℝ := max D.θ D.s₀

abbrev b (T : ℝ) (k : ℕ) : ℝ := bcoefP D.P D.θ T k

abbrev S (T : ℝ) : Finset ℕ := primeSet D.s₀ T

def v (T : ℝ) (n : ℕ) : ℝ := if n ∈ primeSet D.s₀ T then vcoef D.f T n else 0

abbrev B (T : ℝ) (s : ℂ) : ℂ := BmolP D.P D.θ T s

abbrev V (T : ℝ) (s : ℂ) : ℂ := primePoly D.f D.s₀ T s

end Data

def ZV (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => deriv riemannZeta s * D.B T s * (starRingEnd ℂ) (D.V T s))

def ZD (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => Dtr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))

def Zp (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => ptr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))

def ZE (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => Etr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))

def cc (D : Data) (T : ℝ) (k m p : ℕ) : ℝ := D.b T k * dco (Xtr T) m * D.v T p

def tri (D : Data) (T : ℝ) (F : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T), F k m p

def ccs (D : Data) (T : ℝ) (k m p : ℕ) : ℂ :=
  ((cc D T k m p / Real.sqrt ((m : ℝ) * k * p) : ℝ) : ℂ)

def PoleV (w : Weight) (D : Data) (T : ℝ) : ℂ := tri D T fun k m p =>
  (cc D T k m p : ℂ) * (Hc w (I / (2 * T)) / (p : ℂ) + Hc w (-I / (2 * T)) / ((m : ℂ) * k))

def GamV (w : Weight) (D : Data) (T : ℝ) : ℂ := tri D T fun k m p =>
  ccs D T k m p * Gam w T ((m : ℝ) * k / p)

def PsV (w : Weight) (D : Data) (T : ℝ) : ℂ := tri D T fun k m p =>
  ccs D T k m p * Pside w T ((m : ℝ) * k / p)

def ReflV (w : Weight) (D : Data) (T : ℝ) : ℂ := tri D T fun k m p =>
  ccs D T k m p * ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) *
    ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((p : ℝ) * n))))

def GdiagV (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  (D.b T 1 : ℂ) * ∑ p ∈ D.S T, ((D.v T p * Real.log p / p : ℝ) : ℂ) * Gam w T 1

def GoffV (w : Weight) (D : Data) (T : ℝ) : ℂ := GamV w D T - GdiagV w D T

def pois (D : Data) (T : ℝ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ p ∈ D.S T, (D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, (D.b T k : ℂ) *
    ∑' n : ℕ, (Λ n : ℂ) * F k (n * p)

def J0V (w : Weight) (D : Data) (T : ℝ) : ℂ := pois D T fun k N => Iterm1 w T k N 0

def JneV (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  pois D T fun k N => ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k N j

def LsumV (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  pois D T fun k N => ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k N j

def acoefV (k p M : ℕ) : ℝ := ∑ n ∈ M.divisors, Λ n * Real.log ((n : ℝ) * p / k)

def LinVp (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  ∑ p ∈ D.S T, (D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, ((D.b T k / k : ℝ) : ℂ) *
    ∑' M : ℕ, (acoefV k p M : ℂ) * wtwo w.h T ((M : ℝ) * p / k)

def AV (D : Data) (T : ℝ) (k u : ℕ) : ℝ :=
  ∑ p ∈ D.S T, if p ∣ u then D.v T p * acoefV k p (u / p) else 0

def LinV (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  ∑ k ∈ Krange D.θ T, ((D.b T k / k : ℝ) : ℂ) * ∑' u : ℕ, (AV D T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)

def MainV (w : Weight) (D : Data) (T : ℝ) : ℂ :=
  ∑ k ∈ Krange D.θ T, ((D.b T k / k : ℝ) : ℂ) *
    ∑' u : ℕ, (AV D T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)

def F1 (D : Data) (T Mf : ℝ) (n : ℕ) : ℝ := D.v T n / Mf

def F2 (D : Data) (T Mf : ℝ) (n : ℕ) : ℝ := D.v T n * Real.log n / (Mf * Real.log T)

def kred (k p : ℕ) : ℕ := k / Nat.gcd k p

def Iper (w : Weight) (K : ℕ) (Y c : ℝ) : ℝ :=
  ∑' M : ℕ, (BHB.MT.kap2 M + c * Real.log M) * rmean K M * BHB.MT.Hsym w.h (M / Y)

def Qpoly (β₀ β₁ t : ℝ) : ℝ := t ^ 2 / 2 + β₁ * t + β₀

def Aadd (d : ℕ) : ℝ := ∑ q ∈ d.primeFactors, Real.log q ^ 2 * ((q : ℝ) / ((q : ℝ) - 1))

structure Betas where
  β₀ : ℝ
  β₁ : ℝ
  βL : ℝ

def Gdiv (β : Betas) (K : ℕ) (Y c : ℝ) : ℝ :=
  ∑ d ∈ K.divisors, (ArithmeticFunction.moebius (K / d) : ℝ) *
    (Qpoly β.β₀ β.β₁ (Real.log Y - Real.log d) + Aadd d + c * (Real.log Y + β.βL))

abbrev δ : ℝ := 1 / 65536

structure SmoothSums (w : Weight) (β : Betas) : Prop where
  kap2 : ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → Summable (fun j : ℕ => BHB.MT.kap2 j * BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, BHB.MT.kap2 j * BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y * Qpoly β.β₀ β.β₁ (Real.log Y)|
      ≤ C * Y ^ (1 - δ)
  one : ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → Summable (fun j : ℕ => BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y| ≤ C
  log : ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → Summable (fun j : ℕ => Real.log j * BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, Real.log j * BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y * (Real.log Y + β.βL)|
      ≤ C * (1 + Real.log Y)
  val : ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ q : ℕ, q.Prime →
    Summable (fun j : ℕ => (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / Y)) ∧
    |∑' j : ℕ, (padicValNat q j : ℝ) * BHB.MT.Hsym w.h (j / Y) - w.kap1 * Y / ((q : ℝ) - 1)|
      ≤ C * (1 + Real.log Y)

def Phi (D : Data) (β : Betas) (T : ℝ) (p : ℕ) : ℝ :=
  ∑ k ∈ Krange D.θ T, D.b T k *
    Gdiv β (kred k p) (k * T / (2 * π * p)) (Real.log p - Real.log k) / (Nat.totient (kred k p) : ℝ)

end LowBand
end
end Src_LowBand_Defs

section Src_LowBand_Bounds

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

namespace BoundsAux

theorem exists_bound_C1 {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, |g x| ≤ M ∧ |deriv g x| ≤ M := by
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hg.continuous_deriv le_rfl).continuousOn
  refine ⟨max (max M₁ M₂) 1, le_max_right _ _, fun x hx => ⟨?_, ?_⟩⟩
  · have h := hM₁ x hx
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have h := hM₂ x hx
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_right _ _).trans (le_max_left _ _))

theorem norm_term_eq (c : ℝ) {k : ℕ} (hk : 0 < k) (t : ℝ) :
    ‖(c : ℂ) * (k : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖ = |c| / Real.sqrt k := by
  have hs : (1 / 2 + (t : ℂ) * I).re = 1 / 2 := by simp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hk,
    Complex.neg_re, hs, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg k)]
  exact (div_eq_mul_inv _ _).symm

theorem sum_Krange_inv_sqrt_le {a T : ℝ} (hT0 : 0 ≤ T) :
    ∑ k ∈ Krange a T, 1 / Real.sqrt k ≤ 2 * T ^ (a / 2) := by
  calc ∑ k ∈ Krange a T, 1 / Real.sqrt k ≤ 2 * Real.sqrt (⌊ymol a T⌋₊ : ℝ) :=
        BHB.Red.sum_Icc_inv_sqrt_le _
    _ ≤ 2 * Real.sqrt (T ^ a) := by
        have h1 : ((⌊ymol a T⌋₊ : ℕ) : ℝ) ≤ T ^ a := Nat.floor_le (Real.rpow_nonneg hT0 a)
        have := Real.sqrt_le_sqrt h1
        linarith
    _ = 2 * T ^ (a / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0]
        congr 2
        ring

theorem norm_sum_le_of_subset {a T M : ℝ} (hT0 : 0 ≤ T) (hM0 : 0 ≤ M) {s : Finset ℕ}
    (hs : s ⊆ Krange a T) (c : ℕ → ℝ) (hc : ∀ k ∈ s, |c k| ≤ M) (t : ℝ) :
    ‖∑ k ∈ s, (c k : ℂ) * (k : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖ ≤ 2 * M * T ^ (a / 2) := by
  calc ‖∑ k ∈ s, (c k : ℂ) * (k : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖
      ≤ ∑ k ∈ s, ‖(c k : ℂ) * (k : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖ := norm_sum_le _ _
    _ = ∑ k ∈ s, |c k| / Real.sqrt k :=
        Finset.sum_congr rfl fun k hk => norm_term_eq _ (BHB.Red.one_le_of_mem_Krange (hs hk)) t
    _ ≤ ∑ k ∈ s, M * (1 / Real.sqrt k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (hc k hk) (Real.sqrt_nonneg _)
    _ ≤ ∑ k ∈ Krange a T, M * (1 / Real.sqrt k) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => by positivity)
    _ = M * ∑ k ∈ Krange a T, 1 / Real.sqrt k := (Finset.mul_sum _ _ _).symm
    _ ≤ M * (2 * T ^ (a / 2)) := mul_le_mul_of_nonneg_left (sum_Krange_inv_sqrt_le hT0) hM0
    _ = 2 * M * T ^ (a / 2) := by ring

theorem sum_primeSet_log_div_le {a T : ℝ} (ha : 0 ≤ a) (hT : 1 ≤ T) :
    ∑ p ∈ primeSet a T, Real.log p / p ≤ a * Real.log T + (Real.log 4 + 4) := by
  have hT0 : 0 < T := by linarith
  have hx : 1 ≤ T ^ a := Real.one_le_rpow hT ha
  have hm := (abs_le.mp (BHB.MT.mertens_Icc hx)).2
  rw [Real.log_rpow hT0] at hm
  have hsub : primeSet a T ⊆ Finset.Icc 1 ⌊T ^ a⌋₊ := fun p hp => (Finset.mem_filter.mp hp).1
  calc ∑ p ∈ primeSet a T, Real.log p / p = ∑ p ∈ primeSet a T, Λ p / p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊T ^ a⌋₊, Λ n / n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun n _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
    _ ≤ a * Real.log T + (Real.log 4 + 4) := by linarith

end BoundsAux

variable (D : Data)

theorem Data.exists_MP : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, |D.P x| ≤ M ∧ |deriv D.P x| ≤ M :=
  BoundsAux.exists_bound_C1 D.hP

theorem Data.exists_Mf : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, |D.f x| ≤ M ∧ |deriv D.f x| ≤ M :=
  BoundsAux.exists_bound_C1 D.hf

theorem mem_S_iff {T : ℝ} (hT : 1 < T) {p : ℕ} : p ∈ D.S T ↔ p.Prime ∧ (p:ℝ) ≤ T ^ D.s₀ := by
  have h0 : (0:ℝ) ≤ T ^ D.s₀ := Real.rpow_nonneg (by linarith) _
  show p ∈ (Finset.Icc 1 ⌊T ^ D.s₀⌋₊).filter Nat.Prime ↔ _
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, h2⟩, hp⟩
    exact ⟨hp, (Nat.le_floor_iff h0).mp h2⟩
  · rintro ⟨hp, h2⟩
    exact ⟨⟨hp.one_lt.le, (Nat.le_floor_iff h0).mpr h2⟩, hp⟩

theorem abs_b_le {M : ℝ} (hM : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.P x| ≤ M) {T : ℝ} (hT : 1 < T) {k : ℕ}
    (hk : k ∈ Krange D.θ T) : |D.b T k| ≤ M := by
  have hθ := D.hθ
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hky : (k : ℝ) ≤ T ^ D.θ :=
    (Nat.le_floor_iff (Real.rpow_nonneg (by linarith) D.θ)).mp (Finset.mem_Icc.mp hk).2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hy1 : 1 < T ^ D.θ := Real.one_lt_rpow hT hθ
  have hly : 0 < Real.log (T ^ D.θ) := Real.log_pos hy1
  show |bcoefP D.P D.θ T k| ≤ M
  unfold bcoefP ymol
  rw [abs_mul]
  have h1 : |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hx0 : 0 ≤ Real.log (T ^ D.θ / k) / Real.log (T ^ D.θ) :=
    div_nonneg (Real.log_nonneg ((one_le_div hk0).mpr hky)) hly.le
  have hx1 : Real.log (T ^ D.θ / k) / Real.log (T ^ D.θ) ≤ 1 := by
    rw [div_le_one hly]
    exact Real.log_le_log (by positivity) (div_le_self (by positivity) hk1')
  have hP := hM _ ⟨hx0, hx1⟩
  calc _ ≤ 1 * |D.P (Real.log (T ^ D.θ / k) / Real.log (T ^ D.θ))| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ ≤ M := by rw [one_mul]; exact hP

theorem b_eq_zero_of_not_squarefree {T : ℝ} {k : ℕ} (hk : ¬ Squarefree k) : D.b T k = 0 := by
  show bcoefP D.P D.θ T k = 0
  unfold bcoefP
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hk, Int.cast_zero, zero_mul]

theorem abs_v_le {M : ℝ} (hM : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.f x| ≤ M) {T : ℝ} (hT : 1 < T) (n : ℕ) :
    |D.v T n| ≤ M * (Real.log n / Real.log T) ∧ |D.v T n| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hL : 0 < Real.log T := Real.log_pos hT
  have hx0 : 0 ≤ Real.log n / Real.log T := div_nonneg (Real.log_natCast_nonneg n) hL.le
  by_cases hn : n ∈ D.S T
  · have hv : D.v T n = vcoef D.f T n := if_pos hn
    obtain ⟨hp, hpT⟩ := (mem_S_iff D hT).mp hn
    have hx1 : Real.log n / Real.log T ≤ 1 := by
      rw [div_le_one hL]
      have hp0 : (0:ℝ) < n := by exact_mod_cast hp.pos
      calc Real.log n ≤ Real.log (T ^ D.s₀) := Real.log_le_log hp0 hpT
        _ = D.s₀ * Real.log T := Real.log_rpow (by linarith) _
        _ ≤ 1 * Real.log T := mul_le_mul_of_nonneg_right (by linarith [D.hs']) hL.le
        _ = Real.log T := one_mul _
    have hf := hM _ ⟨hx0, hx1⟩
    have h1 : |D.v T n| ≤ M * (Real.log n / Real.log T) := by
      rw [hv]
      unfold vcoef
      rw [abs_mul, abs_of_nonneg hx0, mul_comm M]
      exact mul_le_mul_of_nonneg_left hf hx0
    refine ⟨h1, h1.trans ?_⟩
    calc M * (Real.log n / Real.log T) ≤ M * 1 := mul_le_mul_of_nonneg_left hx1 hM0
      _ = M := mul_one M
  · have hv : D.v T n = 0 := if_neg hn
    rw [hv, abs_zero]
    exact ⟨mul_nonneg hM0 hx0, hM0⟩

theorem v_of_mem {T : ℝ} {n : ℕ} (hn : n ∈ D.S T) : D.v T n = vcoef D.f T n :=
  if_pos hn

theorem norm_B_le : ∃ C : ℝ, ∀ T ≥ (2:ℝ), ∀ t : ℝ, ‖D.B T (1/2 + t*I)‖ ≤ C * T ^ (D.θ/2) := by
  obtain ⟨M, hM1, hM⟩ := D.exists_MP
  refine ⟨2 * M, fun T hT t => ?_⟩
  have hT1 : 1 < T := by linarith
  exact BoundsAux.norm_sum_le_of_subset (by linarith) (by linarith) subset_rfl (fun k => D.b T k)
    (fun k hk => abs_b_le D (fun x hx => (hM x hx).1) hT1 hk) t

theorem norm_V_le : ∃ C : ℝ, ∀ T ≥ (2:ℝ), ∀ t : ℝ, ‖D.V T (1/2 + t*I)‖ ≤ C * T ^ (D.s₀/2) := by
  obtain ⟨M, hM1, hM⟩ := D.exists_Mf
  refine ⟨2 * M, fun T hT t => ?_⟩
  have hT1 : 1 < T := by linarith
  refine BoundsAux.norm_sum_le_of_subset (by linarith) (by linarith) (Finset.filter_subset _ _)
    (fun p => vcoef D.f T p) (fun p hp => ?_) t
  rw [← v_of_mem D hp]
  exact (abs_v_le D (fun x hx => (hM x hx).1) hT1 p).2

theorem sums_k : ∃ C : ℝ, ∀ T ≥ (2:ℝ), ∑ k ∈ Krange D.θ T, |D.b T k| ≤ C * T ^ D.θ ∧
    ∑ k ∈ Krange D.θ T, |D.b T k| / k ≤ C * Real.log T := by
  obtain ⟨M, hM1, hM⟩ := D.exists_MP
  refine ⟨3 * M, fun T hT => ?_⟩
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hb : ∀ k ∈ Krange D.θ T, |D.b T k| ≤ M := fun k hk =>
    abs_b_le D (fun x hx => (hM x hx).1) hT1 hk
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hl2 : (1/2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hy0 : 0 ≤ T ^ D.θ := Real.rpow_nonneg hT0.le _
  have hθ0 := D.hθ
  have hθ1 := D.hθ'
  constructor
  · calc ∑ k ∈ Krange D.θ T, |D.b T k| ≤ ∑ k ∈ Krange D.θ T, M := Finset.sum_le_sum hb
      _ = (Krange D.θ T).card * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T ^ D.θ * M := mul_le_mul_of_nonneg_right (BHB.Red.BD.card_Krange_le hT0.le) hM0
      _ ≤ 3 * M * T ^ D.θ := by nlinarith [mul_nonneg hM0 hy0]
  · have hN : 0 < ⌊ymol D.θ T⌋₊ := Nat.floor_pos.mpr (Real.one_lt_rpow hT1 D.hθ).le
    calc ∑ k ∈ Krange D.θ T, |D.b T k| / k ≤ ∑ k ∈ Krange D.θ T, M * (1 / (k:ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hb k hk) (Nat.cast_nonneg k)
      _ = M * ∑ k ∈ Krange D.θ T, 1 / (k:ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ M * (1 + Real.log (⌊ymol D.θ T⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (BHB.Arith.sum_Icc_one_div_le_one_add_log _) hM0
      _ ≤ M * (1 + D.θ * Real.log T) := by
          have h1 : ((⌊ymol D.θ T⌋₊ : ℕ) : ℝ) ≤ T ^ D.θ := Nat.floor_le hy0
          have h2 := Real.log_le_log (by exact_mod_cast hN) h1
          rw [Real.log_rpow hT0] at h2
          exact mul_le_mul_of_nonneg_left (by linarith) hM0
      _ ≤ 3 * M * Real.log T := by
          have h3 : 1 + D.θ * Real.log T ≤ 3 * Real.log T := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h3 hM0]

theorem sums_p (η : ℝ) (hη : 0 < η) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ∑ p ∈ D.S T, |D.v T p| / p ≤ C ∧ ∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1+η)) ≤ C ∧
    ∑ p ∈ D.S T, |D.v T p| ≤ C * T ^ D.s₀ ∧ ∑ p ∈ D.S T, |D.v T p| * Real.log p / p ≤ C * Real.log T := by
  obtain ⟨M, hM1, hM⟩ := D.exists_Mf
  have hMf : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.f x| ≤ M := fun x hx => (hM x hx).1
  have hK0 : 0 ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); linarith
  refine ⟨M * (1 + 2 * (Real.log 4 + 4)), 2, fun T hT => ?_⟩
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hl2 : (1/2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL : 0 < Real.log T := by linarith
  have hs0 := D.hs
  have hs1 := D.hs'
  have hmert := BoundsAux.sum_primeSet_log_div_le D.hs.le hT1.le
  have hlogp : ∀ p ∈ D.S T, 0 ≤ Real.log p / (p:ℝ) := fun p _ =>
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have h1 : ∑ p ∈ D.S T, |D.v T p| / p ≤ M * (1 + 2 * (Real.log 4 + 4)) := by
    have hKL : M * (Real.log 4 + 4) / Real.log T ≤ M * (2 * (Real.log 4 + 4)) := by
      rw [div_le_iff₀ hL]
      have : 0 ≤ M * (Real.log 4 + 4) := mul_nonneg hM0 hK0
      nlinarith [mul_nonneg this (show 0 ≤ 2 * Real.log T - 1 by linarith)]
    have hsM : M * D.s₀ ≤ M * 1 := mul_le_mul_of_nonneg_left (by linarith) hM0
    calc ∑ p ∈ D.S T, |D.v T p| / p ≤ ∑ p ∈ D.S T, M / Real.log T * (Real.log p / p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          calc |D.v T p| / p ≤ M * (Real.log p / Real.log T) / p :=
                div_le_div_of_nonneg_right (abs_v_le D hMf hT1 p).1 (Nat.cast_nonneg p)
            _ = M / Real.log T * (Real.log p / p) := by ring
      _ = M / Real.log T * ∑ p ∈ D.S T, Real.log p / p := (Finset.mul_sum _ _ _).symm
      _ ≤ M / Real.log T * (D.s₀ * Real.log T + (Real.log 4 + 4)) :=
          mul_le_mul_of_nonneg_left hmert (div_nonneg hM0 hL.le)
      _ = M * D.s₀ + M * (Real.log 4 + 4) / Real.log T := by
          field_simp
      _ ≤ M * (1 + 2 * (Real.log 4 + 4)) := by linarith
  have h2 : ∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1+η)) ≤ ∑ p ∈ D.S T, |D.v T p| / p := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast ((mem_S_iff D hT1).mp hp).1.one_lt.le
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  have h3 : ∑ p ∈ D.S T, |D.v T p| ≤ M * (1 + 2 * (Real.log 4 + 4)) * T ^ D.s₀ := by
    have hc0 : (D.S T).card ≤ (Krange D.s₀ T).card := Finset.card_filter_le _ _
    have hc : ((D.S T).card : ℝ) ≤ T ^ D.s₀ :=
      (Nat.cast_le.mpr hc0).trans (BHB.Red.BD.card_Krange_le hT0.le)
    have hy : 0 ≤ T ^ D.s₀ := Real.rpow_nonneg hT0.le _
    calc ∑ p ∈ D.S T, |D.v T p| ≤ ∑ p ∈ D.S T, M :=
          Finset.sum_le_sum fun p _ => (abs_v_le D hMf hT1 p).2
      _ = (D.S T).card * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T ^ D.s₀ * M := mul_le_mul_of_nonneg_right hc hM0
      _ ≤ M * (1 + 2 * (Real.log 4 + 4)) * T ^ D.s₀ := by
          nlinarith [mul_nonneg (mul_nonneg hM0 hK0) hy]
  have h4 : ∑ p ∈ D.S T, |D.v T p| * Real.log p / p ≤ M * (1 + 2 * (Real.log 4 + 4)) * Real.log T := by
    have hlin : D.s₀ * Real.log T + (Real.log 4 + 4) ≤ (1 + 2 * (Real.log 4 + 4)) * Real.log T := by
      nlinarith [mul_nonneg hK0 (show 0 ≤ 2 * Real.log T - 1 by linarith),
        mul_nonneg (show 0 ≤ 1 - D.s₀ by linarith) hL.le]
    calc ∑ p ∈ D.S T, |D.v T p| * Real.log p / p ≤ ∑ p ∈ D.S T, M * (Real.log p / p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (abs_v_le D hMf hT1 p).2 (hlogp p hp)
      _ = M * ∑ p ∈ D.S T, Real.log p / p := (Finset.mul_sum _ _ _).symm
      _ ≤ M * (D.s₀ * Real.log T + (Real.log 4 + 4)) := mul_le_mul_of_nonneg_left hmert hM0
      _ ≤ M * ((1 + 2 * (Real.log 4 + 4)) * Real.log T) := mul_le_mul_of_nonneg_left hlin hM0
      _ = M * (1 + 2 * (Real.log 4 + 4)) * Real.log T := by ring
  exact ⟨h1, h2.trans h1, h3, h4⟩

end LowBand
end
end Src_LowBand_Bounds

section Src_LowBand_Split

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

namespace SplitAux

theorem norm_BV_le (hRH : RiemannHypothesis) (D : Data) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
    ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ C * T ^ ((D.θ + D.s₀) / 2) := by
  obtain ⟨CB, hCB⟩ := norm_B_le D
  obtain ⟨CV, hCV⟩ := norm_V_le D
  refine ⟨|CB| * |CV|, by positivity, fun T hT ρ => ?_⟩
  have hT0 : 0 < T := by linarith
  have h1 := hCB T hT (ρ : ℂ).im
  have h2 := hCV T hT (ρ : ℂ).im
  rw [← zero_eq hRH ρ] at h1 h2
  have h1' : ‖D.B T ρ‖ ≤ |CB| * T ^ (D.θ / 2) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have h2' : ‖D.V T ρ‖ ≤ |CV| * T ^ (D.s₀ / 2) :=
    h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  rw [norm_mul, Complex.norm_conj]
  calc ‖D.B T ρ‖ * ‖D.V T ρ‖ ≤ (|CB| * T ^ (D.θ / 2)) * (|CV| * T ^ (D.s₀ / 2)) :=
        mul_le_mul h1' h2' (norm_nonneg _) (by positivity)
    _ = |CB| * |CV| * T ^ ((D.θ + D.s₀) / 2) := by
        rw [add_div, Real.rpow_add hT0]; ring

theorem summable_pieces (hRH : RiemannHypothesis) (w : Weight) (D : Data) {T : ℝ} (hT : 2 ≤ T) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (Dtr (Xtr T) ρ * D.B T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (ptr (Xtr T) ρ * D.B T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (Etr (Xtr T) ρ * D.B T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  obtain ⟨M, -, hM⟩ := norm_BV_le hRH D
  refine ⟨?_, ?_, ?_⟩
  · refine summable_zsum_of_poly w hT
      (F := fun s => Dtr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))
      (M := (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * (M * T ^ ((D.θ + D.s₀) / 2))) 0 fun ρ => ?_
    rw [pow_zero, mul_one]
    show ‖Dtr (Xtr T) ρ * D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    exact mul_le_mul (S1Aux.norm_Dtr_le (Xtr T) (S1Aux.zero_re hRH ρ)) (hM T hT ρ) (norm_nonneg _)
      (Finset.sum_nonneg fun m _ => dco_nonneg _ m)
  · obtain ⟨C, hC⟩ := norm_ptr_le 0
    refine summable_zsum_of_poly w hT
      (F := fun s => ptr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))
      (M := (C * Real.sqrt (Xtr T) * Real.log (Xtr T)) * (M * T ^ ((D.θ + D.s₀) / 2))) 0 fun ρ => ?_
    have h := hC (Xtr T) hX (ρ : ℂ).im
    rw [← zero_eq hRH ρ, pow_zero, div_one] at h
    rw [pow_zero, mul_one]
    show ‖ptr (Xtr T) ρ * D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    exact mul_le_mul h (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h)
  · obtain ⟨C, hC⟩ := Etr_poly
    refine summable_zsum_of_poly w hT
      (F := fun s => Etr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))
      (M := C * (M * T ^ ((D.θ + D.s₀) / 2))) 2 fun ρ => ?_
    have h := hC T hT (ρ : ℂ).im
    rw [← zero_eq hRH ρ] at h
    show ‖Etr (Xtr T) ρ * D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    calc ‖Etr (Xtr T) ρ‖ * ‖D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖
        ≤ (C * (1 + |(ρ : ℂ).im|) ^ 2) * (M * T ^ ((D.θ + D.s₀) / 2)) :=
          mul_le_mul h (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h)
      _ = C * (M * T ^ ((D.θ + D.s₀) / 2)) * (1 + |(ρ : ℂ).im|) ^ 2 := by ring

theorem DBV_eq (D : Data) (T : ℝ) (s : ℂ) :
    Dtr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s)
      = ∑ i ∈ D.S T ×ˢ (Krange D.θ T ×ˢ Mrange (Xtr T)),
          (cc D T i.2.1 i.2.2 i.1 : ℂ) *
            (((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s))) := by
  have hV : (starRingEnd ℂ) (D.V T s)
      = ∑ p ∈ D.S T, (vcoef D.f T p : ℂ) * (starRingEnd ℂ) ((p : ℂ) ^ (-s)) := by
    simp only [Data.V, primePoly, map_sum, map_mul, Complex.conj_ofReal]
  have h3 : Dtr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s)
      = (∑ p ∈ D.S T, (vcoef D.f T p : ℂ) * (starRingEnd ℂ) ((p : ℂ) ^ (-s)))
        * ((∑ k ∈ Krange D.θ T, (D.b T k : ℂ) * (k : ℂ) ^ (-s))
          * (∑ m ∈ Mrange (Xtr T), (dco (Xtr T) m : ℂ) * (m : ℂ) ^ (-s))) := by
    rw [hV]
    simp only [Dtr, Data.B, BmolP]
    ring
  rw [h3, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hv : D.v T p = vcoef D.f T p := by
    unfold Data.v
    rw [if_pos hp]
  dsimp only
  unfold cc
  rw [hv, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  push_cast
  ring

theorem triple_mul (s t u : Finset ℕ) (a b c : ℕ → ℝ) :
    ∑ p ∈ s, ∑ k ∈ t, ∑ m ∈ u, a p * b k * c m
      = (∑ p ∈ s, a p) * (∑ k ∈ t, b k) * (∑ m ∈ u, c m) := by
  have h1 : ∀ p k, ∑ m ∈ u, a p * b k * c m = a p * b k * ∑ m ∈ u, c m :=
    fun p k => (Finset.mul_sum _ _ _).symm
  have h2 : ∀ p, ∑ k ∈ t, a p * b k * ∑ m ∈ u, c m = a p * (∑ k ∈ t, b k) * ∑ m ∈ u, c m := by
    intro p
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp only [h1, h2]
  rw [← Finset.sum_mul, ← Finset.sum_mul]

theorem triple_two (s t u : Finset ℕ) (a b c a' b' c' : ℕ → ℝ) (e : ℝ) :
    ∑ p ∈ s, ∑ k ∈ t, ∑ m ∈ u, (a p * b k * c m + a' p * b' k * c' m) * e
      = ((∑ p ∈ s, a p) * (∑ k ∈ t, b k) * (∑ m ∈ u, c m)
        + (∑ p ∈ s, a' p) * (∑ k ∈ t, b' k) * (∑ m ∈ u, c' m)) * e := by
  rw [← triple_mul, ← triple_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_mul]

theorem one_le_of_mem_S (D : Data) {T : ℝ} {p : ℕ} (hp : p ∈ D.S T) : 1 ≤ p :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1

theorem log_sq_le {T : ℝ} (hT : 1 ≤ T) : Real.log T ^ 2 ≤ 4 * T := by
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT
  have hs0 : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have h1 : Real.log (Real.sqrt T) = Real.log T / 2 := Real.log_sqrt hT0.le
  have h2 : Real.log (Real.sqrt T) ≤ Real.sqrt T - 1 := Real.log_le_sub_one_of_pos hs0
  have h3 : Real.log T ≤ 2 * Real.sqrt T := by linarith
  have h4 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  calc Real.log T ^ 2 ≤ (2 * Real.sqrt T) ^ 2 := pow_le_pow_left₀ hL0 h3 2
    _ = 4 * T := by rw [mul_pow, h4]; norm_num

end SplitAux

theorem ZV_split (hRH : RiemannHypothesis) (w : Weight) (D : Data) {T : ℝ} (hT : 2 ≤ T) :
    ZV w D T = -ZD w D T + Zp w D T + ZE w D T := by
  obtain ⟨h1, h2, h3⟩ := SplitAux.summable_pieces hRH w D hT
  unfold ZV ZD Zp ZE zsum
  rw [← tsum_neg, ← (h1.neg).tsum_add h2, ← ((h1.neg).add h2).tsum_add h3]
  refine tsum_congr fun ρ => ?_
  dsimp only
  rw [deriv_zeta_eq (Xtr T) (ρ : ℂ)]
  ring

theorem norm_Zp_le (hRH : RiemannHypothesis) (w : Weight) (D : Data) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖Zp w D T‖ ≤ C * T ^ (3/4 + (D.θ + D.s₀)/2 - 2) * Real.log T := by
  obtain ⟨C, hC⟩ := norm_ptr_le 4
  obtain ⟨M, hM0, hM⟩ := SplitAux.norm_BV_le hRH D
  obtain ⟨Z, hZ⟩ := zero_sum_low w
  refine ⟨|C| * (3 / 2) * M * |Z|, 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hlogX : 0 ≤ Real.log (Xtr T) := Real.log_nonneg (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = |C| * Real.sqrt (Xtr T) * Real.log (Xtr T) * (M * T ^ ((D.θ + D.s₀) / 2)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(fun s => ptr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s)) (ρ : ℂ)‖
        ≤ (fun s : ℂ => K / (1 + |s.im|) ^ 4) (ρ : ℂ) := by
    intro ρ
    have h := hC (Xtr T) hX (ρ : ℂ).im
    rw [← zero_eq hRH ρ] at h
    have h' : ‖ptr (Xtr T) ρ‖
        ≤ |C| * Real.sqrt (Xtr T) * Real.log (Xtr T) / (1 + |(ρ : ℂ).im|) ^ 4 := by
      refine h.trans ?_
      gcongr
      exact le_abs_self C
    dsimp only
    rw [mul_assoc, norm_mul]
    calc ‖ptr (Xtr T) ρ‖ * ‖D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖
        ≤ (|C| * Real.sqrt (Xtr T) * Real.log (Xtr T) / (1 + |(ρ : ℂ).im|) ^ 4)
            * (M * T ^ ((D.θ + D.s₀) / 2)) :=
          mul_le_mul h' (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h')
      _ = K / (1 + |(ρ : ℂ).im|) ^ 4 := by rw [hK]; ring
  obtain ⟨hs, hle⟩ := hZ T hT
  have hsumm : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 4) * w.h ((ρ : ℂ).im / T)) :=
    (hs.mul_left K).congr fun ρ => by ring
  have h1 := (norm_zsum_le w (F := fun s => ptr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))
    (g := fun s : ℂ => K / (1 + |s.im|) ^ 4) hF hsumm).2
  have h2 : ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 4) * w.h ((ρ : ℂ).im / T)
        = K * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) / (1 + |(ρ : ℂ).im|) ^ 4 := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ρ => by ring
  unfold Zp
  refine h1.trans ?_
  rw [h2]
  calc K * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) / (1 + |(ρ : ℂ).im|) ^ 4
      ≤ K * (|Z| / T ^ 2) :=
        mul_le_mul_of_nonneg_left (hle.trans (div_le_div_of_nonneg_right (le_abs_self Z) (by positivity)))
          hK0
    _ = |C| * (3 / 2) * M * |Z| * T ^ (3/4 + (D.θ + D.s₀)/2 - 2) * Real.log T := by
        rw [hK, sqrt_Xtr hT0, log_Xtr hT0, Real.rpow_sub hT0, Real.rpow_add hT0, Real.rpow_two]
        field_simp

theorem norm_ZE_le (hRH : RiemannHypothesis) (w : Weight) (D : Data) : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ‖ZE w D T‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := Etr_small 3
  obtain ⟨C₂, hC₂⟩ := Etr_poly
  obtain ⟨D₀, hD₀⟩ := zero_sum_poly w 0
  obtain ⟨D₂, hD₂⟩ := zero_sum_poly w 2
  obtain ⟨D₃, hD₃⟩ := zero_sum_tail w 2 1
  obtain ⟨M, hM0, hM⟩ := SplitAux.norm_BV_le hRH D
  refine ⟨M * (|C₁| * |D₀|) + M * (|C₂| * |D₃|), 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hlogT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT0]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ ((D.θ + D.s₀) / 2) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huT : u ≤ T := by
    rw [hu]
    calc T ^ ((D.θ + D.s₀) / 2) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith [D.hθ', D.hs'])
      _ = T := Real.rpow_one T
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = M * u * (|C₁| / T ^ 3) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = M * u * |C₂| := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity

  have hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(fun s => Etr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s)) (ρ : ℂ)‖
        ≤ (fun s : ℂ => a + b * ((1 + |s.im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |s.im| then 1 else 0))) (ρ : ℂ) := by
    intro ρ
    have hB : ‖D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ M * u := by
      rw [hu]
      exact hM T hT ρ
    dsimp only
    rw [mul_assoc, norm_mul]
    by_cases hγ : T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im|
    · have h := hC₂ T hT (ρ : ℂ).im
      rw [← zero_eq hRH ρ] at h
      have h' : ‖Etr (Xtr T) ρ‖ ≤ |C₂| * (1 + |(ρ : ℂ).im|) ^ 2 :=
        h.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
      rw [if_pos hγ, mul_one]
      calc ‖Etr (Xtr T) ρ‖ * ‖D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖
          ≤ (|C₂| * (1 + |(ρ : ℂ).im|) ^ 2) * (M * u) :=
            mul_le_mul h' hB (norm_nonneg _) ((norm_nonneg _).trans h')
        _ = b * (1 + |(ρ : ℂ).im|) ^ 2 := by rw [hb]; ring
        _ ≤ a + b * (1 + |(ρ : ℂ).im|) ^ 2 := le_add_of_nonneg_left ha0
    · have h := hC₁ T hT (ρ : ℂ).im (not_lt.mp hγ)
      rw [← zero_eq hRH ρ] at h
      have h' : ‖Etr (Xtr T) ρ‖ ≤ |C₁| / T ^ 3 :=
        h.trans (div_le_div_of_nonneg_right (le_abs_self C₁) (by positivity))
      rw [if_neg hγ, mul_zero, mul_zero, add_zero]
      calc ‖Etr (Xtr T) ρ‖ * ‖D.B T ρ * (starRingEnd ℂ) (D.V T ρ)‖
          ≤ (|C₁| / T ^ 3) * (M * u) :=
            mul_le_mul h' hB (norm_nonneg _) ((norm_nonneg _).trans h')
        _ = a := by rw [ha]; ring

  have hs0 := (hD₀ T hT).1
  have hs2 := (hD₂ T hT).1
  have hs3 : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
        * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)) := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hs2
    · have := w.h_nonneg ((ρ : ℂ).im / T)
      split_ifs <;> positivity
    · have h1 : 0 ≤ (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T) :=
        mul_nonneg (by positivity) (w.h_nonneg _)
      split_ifs
      · rw [mul_one]
      · rw [mul_zero]; exact h1
  have heq : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (a + b * ((1 + |(ρ : ℂ).im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0))) * w.h ((ρ : ℂ).im / T)
        = a * ((Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T))
          + b * ((Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)) := by
    intro ρ
    rw [pow_zero]
    ring
  have hsA := hs0.mul_left a
  have hsB := hs3.mul_left b
  have hsumm : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (a + b * ((1 + |(ρ : ℂ).im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0))) * w.h ((ρ : ℂ).im / T)) :=
    (hsA.add hsB).congr fun ρ => (heq ρ).symm
  have h1 := (norm_zsum_le w (F := fun s => Etr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))
    (g := fun s : ℂ => a + b * ((1 + |s.im|) ^ 2
      * (if T ^ (5 / 4 : ℝ) < |s.im| then 1 else 0))) hF hsumm).2
  rw [tsum_congr heq, hsA.tsum_add hsB, tsum_mul_left, tsum_mul_left] at h1
  have h0 := (hD₀ T hT).2
  have h3 := hD₃ T hT
  have hT3 : 0 < T ^ 3 := by positivity

  have hA : a * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T)
        ≤ M * (|C₁| * |D₀|) := by
    have e : D₀ * T ^ (0 + 1) * Real.log T ≤ |D₀| * T * Real.log T := by
      rw [zero_add, pow_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self D₀) hT0.le) hlog0
    have huL : u * Real.log T ≤ T * T := mul_le_mul huT hlogT hlog0 hT0.le
    calc a * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T)
        ≤ a * (|D₀| * T * Real.log T) := mul_le_mul_of_nonneg_left (h0.trans e) ha0
      _ = M * (|C₁| * |D₀|) * ((u * Real.log T) / (T * T)) := by
          rw [ha]
          field_simp
      _ ≤ M * (|C₁| * |D₀|) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]
          exact huL
      _ = M * (|C₁| * |D₀|) := mul_one _
  have hBd : b * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
        * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)
        ≤ M * (|C₂| * |D₃|) := by
    have e : D₃ / T ^ 1 ≤ |D₃| / T := by
      rw [pow_one]
      exact div_le_div_of_nonneg_right (le_abs_self D₃) hT0.le
    calc b * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)
        ≤ b * (|D₃| / T) := mul_le_mul_of_nonneg_left (h3.trans e) hb0
      _ = M * (|C₂| * |D₃|) * (u / T) := by rw [hb]; ring
      _ ≤ M * (|C₂| * |D₃|) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one hT0]
          exact huT
      _ = M * (|C₂| * |D₃|) := mul_one _
  unfold ZE
  exact h1.trans (add_le_add hA hBd)

theorem ZD_eq_tri (hRH : RiemannHypothesis) (w : Weight) (D : Data) {T : ℝ} (hT : 2 ≤ T) :
    ZD w D T = tri D T fun k m p => ccs D T k m p * Kx w.h T ((m:ℝ) * k / p) := by
  have hT0 : 0 < T := by linarith
  have hN : ∀ i ∈ D.S T ×ˢ (Krange D.θ T ×ˢ Mrange (Xtr T)), 1 ≤ i.2.2 * i.2.1 ∧ 1 ≤ i.1 := by
    intro i hi
    obtain ⟨hp, hkm⟩ := Finset.mem_product.mp hi
    obtain ⟨hk, hm⟩ := Finset.mem_product.mp hkm
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ?_ ?_), SplitAux.one_le_of_mem_S D hp⟩
    · exact Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1
    · exact Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
  have hfun : (fun s => Dtr (Xtr T) s * D.B T s * (starRingEnd ℂ) (D.V T s))
      = fun s => ∑ i ∈ D.S T ×ˢ (Krange D.θ T ×ˢ Mrange (Xtr T)),
          (cc D T i.2.1 i.2.2 i.1 : ℂ) *
            (((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s))) :=
    funext (SplitAux.DBV_eq D T)
  unfold ZD
  rw [hfun, S1Aux.zsum_finset_sum w.h T (D.S T ×ˢ (Krange D.θ T ×ˢ Mrange (Xtr T)))
    (fun i => (cc D T i.2.1 i.2.2 i.1 : ℂ))
    (fun i s => ((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s)))
    (fun i hi => (zsum_cpow_mul_conj hRH w hT0 (hN i hi).1 (hN i hi).2).1)]
  unfold tri
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => ?_
  have hN' := hN (p, (k, m)) (Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hk, hm⟩⟩)
  have hmk : 1 ≤ m * k := hN'.1
  have hp1 : 1 ≤ p := hN'.2
  dsimp only
  rw [(zsum_cpow_mul_conj hRH w hT0 hmk hp1).2]
  unfold ccs
  push_cast
  ring

theorem ZD_eq (hRH : RiemannHypothesis) (w : Weight) (D : Data) {T : ℝ} (hT : 2 ≤ T) :
    ZD w D T = PoleV w D T + GamV w D T - PsV w D T := by
  have hT0 : 0 < T := by linarith
  rw [ZD_eq_tri hRH w D hT]
  unfold PoleV GamV PsV tri
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast SplitAux.one_le_of_mem_S D hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hx : 0 < (m : ℝ) * k / p := by positivity
  dsimp only
  rw [Kx_eq hRH w hT0 hx]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt ((m : ℝ) * k / p) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hx
  have hss : s * s * p = (m : ℝ) * k := by
    rw [hs, Real.mul_self_sqrt hx.le]
    field_simp
  have ha : Real.sqrt ((m : ℝ) * k * p) = s * p := by
    rw [show (m : ℝ) * k * p = (s * p) * (s * p) by rw [← hss]; ring]
    exact Real.sqrt_mul_self (by positivity)
  rw [← hs]
  unfold ccs
  rw [ha]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast hp0.ne')
  have hssC : (m : ℂ) * k = (s : ℂ) * s * p := by exact_mod_cast hss.symm
  have e1 : ((cc D T k m p / (s * p) : ℝ) : ℂ) * (Hc w (I / (2 * T)) * (s : ℂ))
      = (cc D T k m p : ℂ) * (Hc w (I / (2 * T)) / (p : ℂ)) := by
    push_cast
    field_simp
  have e2 : ((cc D T k m p / (s * p) : ℝ) : ℂ) * (Hc w (-I / (2 * T)) / (s : ℂ))
      = (cc D T k m p : ℂ) * (Hc w (-I / (2 * T)) / ((m : ℂ) * k)) := by
    rw [hssC]
    push_cast
    field_simp
  linear_combination e1 + e2

theorem norm_PoleV_le (w : Weight) (D : Data) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖PoleV w D T‖ ≤ C * T ^ (1/2 + D.θ) * Real.log T := by
  obtain ⟨CH, TH, hH⟩ := norm_Hc_le w
  obtain ⟨Ck, hk⟩ := sums_k D
  obtain ⟨Cp, Tp, hp⟩ := sums_p D 1 one_pos
  refine ⟨54 * (CH * Cp * Ck), max (max TH Tp) 3, fun T hT => ?_⟩
  have hTH : TH ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTp : Tp ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hL1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he
  obtain ⟨hH1, hH2⟩ := hH T hTH
  obtain ⟨hk1, hk2⟩ := hk T hT2
  obtain ⟨hp1, -, hp3, -⟩ := hp T hTp

  have hCHT : 0 ≤ CH / T := (norm_nonneg _).trans hH1
  have hCH : 0 ≤ CH := by
    by_contra hneg
    push Not at hneg
    have := div_neg_of_neg_of_pos hneg hT0
    linarith
  have hCp : 0 ≤ Cp :=
    (Finset.sum_nonneg fun p _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)).trans hp1
  have hCk : 0 ≤ Ck := by
    have h0 : 0 ≤ Ck * T ^ D.θ := (Finset.sum_nonneg fun k _ => abs_nonneg _).trans hk1
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hT0 D.θ)
    linarith

  have hS : ‖PoleV w D T‖ ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
      (|D.v T p| / p * |D.b T k| * dco (Xtr T) m
        + |D.v T p| * (|D.b T k| / k) * (dco (Xtr T) m / m)) * (CH / T) := by
    unfold PoleV tri
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast SplitAux.one_le_of_mem_S D hp
    have hcc : |cc D T k m p| = |D.b T k| * dco (Xtr T) m * |D.v T p| := by
      unfold cc
      rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ m)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcc]
    have e1 : ‖Hc w (I / (2 * T)) / (p : ℂ)‖ ≤ (CH / T) / p := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hH1 (by positivity)
    have e2 : ‖Hc w (-I / (2 * T)) / ((m : ℂ) * k)‖ ≤ (CH / T) / (m * k) := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hH2 (by positivity)
    have h0 : 0 ≤ |D.b T k| * dco (Xtr T) m * |D.v T p| :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (dco_nonneg _ m)) (abs_nonneg _)
    calc |D.b T k| * dco (Xtr T) m * |D.v T p|
          * ‖Hc w (I / (2 * T)) / (p : ℂ) + Hc w (-I / (2 * T)) / ((m : ℂ) * k)‖
        ≤ |D.b T k| * dco (Xtr T) m * |D.v T p| * ((CH / T) / p + (CH / T) / (m * k)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add e1 e2)) h0
      _ = (|D.v T p| / p * |D.b T k| * dco (Xtr T) m
            + |D.v T p| * (|D.b T k| / k) * (dco (Xtr T) m / m)) * (CH / T) := by ring
  rw [SplitAux.triple_two] at hS

  have hl := S1Aux.log_two_Xtr_le hT2
  have hl0 := S1Aux.log_two_Xtr_nonneg hT1
  have hX0 := Xtr_pos hT0
  have hd1 : ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m ≤ 6 * Xtr T * Real.log T := by
    refine (sum_dco_le (one_le_Xtr hT1)).trans ?_
    nlinarith
  have hd2 : ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m ≤ 12 * Real.log T ^ 2 := by
    refine (sum_dco_div_le (one_le_Xtr hT1)).trans ?_
    nlinarith
  have hdn1 : 0 ≤ ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m :=
    Finset.sum_nonneg fun m _ => dco_nonneg _ m
  have hdn2 : 0 ≤ ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m :=
    Finset.sum_nonneg fun m _ => div_nonneg (dco_nonneg _ m) (Nat.cast_nonneg _)
  have hbn1 : 0 ≤ ∑ k ∈ Krange D.θ T, |D.b T k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hbn2 : 0 ≤ ∑ k ∈ Krange D.θ T, |D.b T k| / k :=
    Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hA : (∑ p ∈ D.S T, |D.v T p| / p) * (∑ k ∈ Krange D.θ T, |D.b T k|)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m)
      ≤ Cp * (Ck * T ^ D.θ) * (6 * Xtr T * Real.log T) :=
    mul_le_mul (mul_le_mul hp1 hk1 hbn1 hCp) hd1 hdn1 (by positivity)
  have hB : (∑ p ∈ D.S T, |D.v T p|) * (∑ k ∈ Krange D.θ T, |D.b T k| / k)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m)
      ≤ (Cp * T ^ D.s₀) * (Ck * Real.log T) * (12 * Real.log T ^ 2) :=
    mul_le_mul (mul_le_mul hp3 hk2 hbn2 (by positivity)) hd2 hdn2 (by positivity)
  have hXe : Xtr T = T ^ (1 / 2 : ℝ) * T := by
    unfold Xtr
    rw [← Real.rpow_add_one hT0.ne']
    norm_num
  have key : (Cp * (Ck * T ^ D.θ) * (6 * Xtr T * Real.log T)
        + (Cp * T ^ D.s₀) * (Ck * Real.log T) * (12 * Real.log T ^ 2)) * (CH / T)
      = 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ D.θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (T ^ D.s₀ * (Real.log T ^ 2 / T)) := by
    rw [hXe]
    field_simp
  have hsec : T ^ D.s₀ * (Real.log T ^ 2 / T) ≤ 4 * (T ^ (1 / 2 : ℝ) * T ^ D.θ) := by
    have h1 : Real.log T ^ 2 / T ≤ 4 := by
      rw [div_le_iff₀ hT0]
      linarith [SplitAux.log_sq_le hT1]
    have h2 : T ^ D.s₀ ≤ T ^ (1 / 2 : ℝ) * T ^ D.θ := by
      rw [← Real.rpow_add hT0]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [D.hs', D.hθ])
    calc T ^ D.s₀ * (Real.log T ^ 2 / T) ≤ (T ^ (1 / 2 : ℝ) * T ^ D.θ) * 4 :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 4 * (T ^ (1 / 2 : ℝ) * T ^ D.θ) := by ring
  have hQ : 0 ≤ CH * Cp * Ck := by positivity
  calc ‖PoleV w D T‖
      ≤ ((∑ p ∈ D.S T, |D.v T p| / p) * (∑ k ∈ Krange D.θ T, |D.b T k|)
          * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m)
        + (∑ p ∈ D.S T, |D.v T p|) * (∑ k ∈ Krange D.θ T, |D.b T k| / k)
          * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m)) * (CH / T) := hS
    _ ≤ (Cp * (Ck * T ^ D.θ) * (6 * Xtr T * Real.log T)
        + (Cp * T ^ D.s₀) * (Ck * Real.log T) * (12 * Real.log T ^ 2)) * (CH / T) :=
        mul_le_mul_of_nonneg_right (add_le_add hA hB) hCHT
    _ = 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ D.θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (T ^ D.s₀ * (Real.log T ^ 2 / T)) := key
    _ ≤ 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ D.θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (4 * (T ^ (1 / 2 : ℝ) * T ^ D.θ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsec (mul_nonneg (mul_nonneg (by norm_num) hQ) hL0))
    _ = 54 * (CH * Cp * Ck) * T ^ (1/2 + D.θ) * Real.log T := by
        rw [Real.rpow_add hT0]
        ring

end LowBand
end
end Src_LowBand_Split

section Src_LowBand_Gamma

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

namespace GammaAux

theorem kappa_lt_gap (D : Data) (κ : ℝ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, κ * (T ^ D.s₀ + 1) < T := by
  refine ⟨4 * κ ^ 2 + 4, by nlinarith [sq_nonneg κ], fun T hT => ?_⟩
  have hT1 : 1 ≤ T := by nlinarith [sq_nonneg κ]
  have hT0 : 0 ≤ T := by linarith
  set s := Real.sqrt T with hs
  have hs2 : s ^ 2 = T := Real.sq_sqrt hT0
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hT1
  have hκs : 2 * |κ| < s := by
    rw [hs]
    refine (Real.lt_sqrt (by positivity)).mpr ?_
    rw [mul_pow, sq_abs]; linarith
  have hrp : T ^ D.s₀ ≤ s := by
    rw [hs, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [D.hs'])
  have hrp0 : 0 ≤ T ^ D.s₀ := Real.rpow_nonneg hT0 _
  calc κ * (T ^ D.s₀ + 1) ≤ |κ| * (T ^ D.s₀ + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity)
    _ ≤ |κ| * (2 * s) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg κ)
    _ = (2 * |κ|) * s := by ring
    _ < s * s := mul_lt_mul_of_pos_right hκs (by linarith)
    _ = T := by rw [← hs2]; ring

theorem mem_S {D : Data} {T : ℝ} (hT : 0 ≤ T) {p : ℕ} (hp : p ∈ D.S T) :
    p.Prime ∧ (p : ℝ) ≤ T ^ D.s₀ := by
  unfold Data.S primeSet Krange at hp
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  refine ⟨hp.2, ?_⟩
  have h1 : (p : ℝ) ≤ (⌊ymol D.s₀ T⌋₊ : ℝ) := by exact_mod_cast hp.1.2
  exact h1.trans (Nat.floor_le (by unfold ymol; positivity))

end GammaAux

theorem norm_Gam_near (w : Weight) : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∀ x : ℝ, 0 < x → w.kappa < T * |Real.log x| →
    ‖Gam w T x‖ ≤ C * T / (1 + T ^ 2 * Real.log x ^ 2) + C / T := by
  obtain ⟨Cg, hCg⟩ := w.gammaBound
  obtain ⟨CR, hCR0, hCR⟩ := TMA.Kernel.norm_Rterm_le w.toHeightWeight
  refine ⟨max Cg CR, 2, fun T hT x hx hκ => ?_⟩
  have hT2 : 2 ≤ T := hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hL : Real.log T ≠ 0 := (Real.log_pos hT1).ne'
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = -(Real.log x) / Real.log T := ⟨_, rfl⟩
  have hA : TMA.Asc T σ * 1 = -(T * Real.log x) := by
    unfold TMA.Asc; rw [hσ]; field_simp
  rw [← gamma_Fpk w hT0 x, Fpk_eq_Fx w hT1 x, ← hσ,
    TMA.Kernel.gamma_split w.toHeightWeight hT0, hA]
  have hpk : TMA.packet w.k T σ 0 1 = 0 := by
    unfold TMA.packet
    rw [sub_zero, hA, neg_neg, TMA.Kernel.k_eq_zero_of_lt w.toHeightWeight, mul_zero]
    rw [abs_mul, abs_of_pos hT0]; exact hκ
  rw [hpk, mul_zero, zero_add]
  have hk : ‖TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))‖
      ≤ Cg / (1 + (-(T * Real.log x)) ^ 2) := hCg T hT2 _
  have h2 : (-(T * Real.log x)) ^ 2 = T ^ 2 * Real.log x ^ 2 := by ring
  rw [h2] at hk
  have hR := hCR T hT1.le (-(T * Real.log x))
  have hden : 0 < 1 + T ^ 2 * Real.log x ^ 2 := by positivity
  have hk' : ‖(T : ℂ) * TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))‖
      ≤ max Cg CR * T / (1 + T ^ 2 * Real.log x ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
    calc T * ‖TMA.Kernel.komega w.toHeightWeight T (-(T * Real.log x))‖
        ≤ T * (Cg / (1 + T ^ 2 * Real.log x ^ 2)) := by gcongr
      _ ≤ T * (max Cg CR / (1 + T ^ 2 * Real.log x ^ 2)) := by
          gcongr; exact le_max_left _ _
      _ = max Cg CR * T / (1 + T ^ 2 * Real.log x ^ 2) := by ring
  have hR' : ‖TMA.Kernel.Rterm w.toHeightWeight T (-(T * Real.log x))‖ ≤ max Cg CR / T :=
    hR.trans (by gcongr; exact le_max_right _ _)
  exact (norm_add_le _ _).trans (add_le_add hk' hR')

theorem Gam_one (w : Weight) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖Gam w T 1 - ((w.kap1 * T * Real.log (T / (2 * π)) / (2 * π) : ℝ) : ℂ)‖ ≤ C * T := by
  obtain ⟨Cg, hCg⟩ := w.gammaBound
  obtain ⟨CR, hCR0, hCR⟩ := TMA.Kernel.norm_Rterm_le w.toHeightWeight
  refine ⟨Cg + CR, 2, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hσ : -(Real.log 1) / Real.log T = 0 := by simp
  have hA : TMA.Asc T 0 * 1 = 0 := by unfold TMA.Asc; ring
  rw [← gamma_Fpk w hT0 1, Fpk_eq_Fx w hT1 1, hσ, TMA.Kernel.gamma_split w.toHeightWeight hT0, hA]
  have hk0 : w.k 0 = ((w.kap1 / (2 * π) : ℝ) : ℂ) := by
    have h := w.inv 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, neg_zero] at h
    rw [← h, integral_complex_ofReal]
    unfold TMA.HeightWeight.kap1
    push_cast; ring
  have hpk : TMA.packet w.k T 0 0 1 = (T : ℂ) * ((w.kap1 / (2 * π) : ℝ) : ℂ) := by
    unfold TMA.packet
    rw [sub_zero, hA, neg_zero, hk0]
  rw [hpk]
  have hsplit : (Real.log (T / (2 * π)) : ℂ) * ((T : ℂ) * ((w.kap1 / (2 * π) : ℝ) : ℂ))
      + (T : ℂ) * TMA.Kernel.komega w.toHeightWeight T 0 + TMA.Kernel.Rterm w.toHeightWeight T 0
      - ((w.kap1 * T * Real.log (T / (2 * π)) / (2 * π) : ℝ) : ℂ)
      = (T : ℂ) * TMA.Kernel.komega w.toHeightWeight T 0 + TMA.Kernel.Rterm w.toHeightWeight T 0 := by
    push_cast; ring
  rw [hsplit]
  have hk : ‖TMA.Kernel.komega w.toHeightWeight T 0‖ ≤ Cg := by
    have h := hCg T hT2 0
    have h' : Cg / (1 + (0:ℝ) ^ 2) = Cg := by norm_num
    rw [h'] at h
    exact h
  have hR := hCR T hT1.le 0
  have hk' : ‖(T : ℂ) * TMA.Kernel.komega w.toHeightWeight T 0‖ ≤ Cg * T := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
    nlinarith
  have hR' : ‖TMA.Kernel.Rterm w.toHeightWeight T 0‖ ≤ CR * T := by
    refine hR.trans ?_
    have hTT : 1 ≤ T * T := by nlinarith
    rw [div_le_iff₀ hT0]; nlinarith [mul_le_mul_of_nonneg_left hTT hCR0]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ Cg * T + CR * T := add_le_add hk' hR'
    _ = (Cg + CR) * T := by ring

theorem GamV_diag (w : Weight) (D : Data) : ∃ T₀ : ℝ, ∀ T ≥ T₀, GoffV w D T = tri D T fun k m p =>
    if m * k = p then 0 else ccs D T k m p * Gam w T ((m:ℝ) * k / p) := by
  refine ⟨2, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have h1K : 1 ∈ Krange D.θ T := by
    unfold Krange ymol
    refine Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩
    rw [Nat.cast_one]; exact Real.one_le_rpow hT1 D.hθ.le
  have key : ∀ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
      (if m * k = p then ccs D T k m p * Gam w T ((m:ℝ) * k / p) else 0)
      = (D.b T 1 : ℂ) * (((D.v T p * Real.log p / p : ℝ) : ℂ) * Gam w T 1) := by
    intro p hp
    obtain ⟨hpp, hpT⟩ := GammaAux.mem_S hT0.le hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hpX : (p : ℝ) ≤ Xtr T := by
      refine hpT.trans ?_
      unfold Xtr
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [D.hs'])
    have hX0 : 0 < Xtr T := by unfold Xtr; positivity
    have hpM : p ∈ Mrange (Xtr T) := by
      unfold Mrange
      refine Finset.mem_Icc.mpr ⟨hpp.one_lt.le, Nat.le_floor ?_⟩
      linarith
    rw [Finset.sum_eq_single 1]
    · simp only [mul_one]
      rw [Finset.sum_ite_eq' (Mrange (Xtr T)) p, if_pos hpM]
      have hdco : dco (Xtr T) p = Real.log p := by
        unfold dco
        rw [vcut_of_abs_le_one, mul_one]
        rw [abs_of_nonneg (by positivity), div_le_one hX0]; exact hpX
      have hsq : Real.sqrt ((p : ℝ) * ((1 : ℕ) : ℝ) * p) = p := by
        rw [Nat.cast_one, mul_one]; exact Real.sqrt_mul_self hpR.le
      have hx1 : (p : ℝ) * ((1 : ℕ) : ℝ) / p = 1 := by
        rw [Nat.cast_one, mul_one, div_self hpR.ne']
      unfold ccs cc
      rw [hsq, hx1, hdco]
      push_cast; ring
    · intro k hk hk1
      refine Finset.sum_eq_zero fun m hm => ?_
      split_ifs with h
      · have hdvd : k ∣ p := ⟨m, by rw [← h]; ring⟩
        rcases hpp.eq_one_or_self_of_dvd k hdvd with h1 | h1
        · exact absurd h1 hk1
        · subst h1
          have hm1 : m = 1 := by
            have hk0 : 0 < k := hpp.pos
            have : m * k = 1 * k := by rw [h, one_mul]
            exact Nat.eq_of_mul_eq_mul_right hk0 this
          subst hm1
          simp [ccs, cc, dco_one]
      · rfl
    · intro h; exact absurd h1K h
  unfold GoffV GamV GdiagV
  rw [sub_eq_iff_eq_add, Finset.mul_sum]
  unfold tri
  rw [← Finset.sum_congr rfl key, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : m * k = p <;> simp [h]

namespace GammaAux

theorem kappa_lt_mul_log {κ T : ℝ} (hT : 0 < T) {p N : ℕ} (hp : 0 < p) (hN : 0 < N)
    (hne : p ≠ N) (hgap : κ * ((p:ℝ) + 1) < T) : κ < T * |Real.log ((N:ℝ) / p)| := by
  have hg := FejerPrimeMoments.integer_gap hp hN hne
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  rw [Real.log_div hNR.ne' hpR.ne', abs_sub_comm]
  have h2 : κ < T * (1 / ((p : ℝ) + 1)) := by
    rw [mul_one_div, lt_div_iff₀ (by positivity)]; exact hgap
  exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_left hg hT.le)

theorem sqrt_rpow_le {T a : ℝ} (hT : 1 ≤ T) (ha : a ≤ 1 / 2) : Real.sqrt (T ^ a) ≤ T ^ (1/4 : ℝ) := by
  have hT0 : 0 ≤ T := by linarith
  have hq : (T ^ (1/4 : ℝ)) ^ 2 = T ^ (1/2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  calc Real.sqrt (T ^ a) ≤ Real.sqrt ((T ^ (1/4 : ℝ)) ^ 2) := by
        rw [hq]; exact Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_le hT ha)
    _ = T ^ (1/4 : ℝ) := Real.sqrt_sq (Real.rpow_nonneg hT0 _)

theorem sum_inv_sqrt_floor_le {N : ℝ} (hN : 0 ≤ N) :
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, 1 / Real.sqrt n ≤ 2 * Real.sqrt N :=
  (sum_Icc_inv_sqrt_le _).trans (by gcongr; exact Nat.floor_le hN)

theorem far_sum (D : Data) {T : ℝ} (hT : 1 ≤ T) :
    ∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
      1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)) ≤ 16 * T ^ (1/4 : ℝ) * T := by
  have hT0 : 0 ≤ T := by linarith
  set q := T ^ (1/4 : ℝ) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hT0 _
  have hq4 : q ^ 4 = T := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  have hq6 : q ^ 6 = Xtr T := by
    rw [hq, Xtr, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hSp : ∑ p ∈ D.S T, 1 / Real.sqrt p ≤ 2 * q := by
    have h1 : ∑ p ∈ D.S T, 1 / Real.sqrt p ≤ ∑ n ∈ Finset.Icc 1 ⌊ymol D.s₀ T⌋₊, 1 / Real.sqrt n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    refine h1.trans ((sum_inv_sqrt_floor_le (by unfold ymol; positivity)).trans ?_)
    have := sqrt_rpow_le hT D.hs'.le
    unfold ymol; linarith
  have hSk : ∑ k ∈ Krange D.θ T, 1 / Real.sqrt k ≤ 2 * q := by
    refine (sum_inv_sqrt_floor_le (by unfold ymol; positivity)).trans ?_
    have := sqrt_rpow_le hT D.hθ'.le
    unfold ymol; linarith
  have hSm : ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m ≤ 4 * q ^ 3 := by
    refine (sum_inv_sqrt_floor_le (by rw [← hq6]; positivity)).trans ?_
    have h2 : Real.sqrt (2 * Xtr T) ≤ 2 * q ^ 3 := by
      rw [Real.sqrt_le_left (by positivity), ← hq6]
      nlinarith [pow_nonneg hq0 6]
    linarith
  calc (∑ p ∈ D.S T, 1 / Real.sqrt p) * ((∑ k ∈ Krange D.θ T, 1 / Real.sqrt k)
          * ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m)
      ≤ (2 * q) * ((2 * q) * (4 * q ^ 3)) := by
        gcongr
    _ = 16 * q * q ^ 4 := by ring
    _ = 16 * q * T := by rw [hq4]

theorem near_sum (D : Data) {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) :
    ∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
      (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      ≤ 18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.θ T⌋₊ : ℕ)) := by
  rw [Finset.sum_comm]
  have hk : ∀ k ∈ Krange D.θ T, ∑ p ∈ D.S T, ∑ m ∈ Mrange (Xtr T),
      (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      ≤ ∑ m ∈ Finset.Ioc 0 ⌊M / k⌋₊, ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 := by
    intro k _
    rw [Finset.sum_comm]
    have hnn : ∀ m : ℕ, 0 ≤ ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 := fun m =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    calc ∑ m ∈ Mrange (Xtr T), ∑ p ∈ D.S T,
          (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
        = ∑ m ∈ Mrange (Xtr T), (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
            ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs
          · rw [Finset.mul_sum]
          · simp
      _ = ∑ m ∈ (Mrange (Xtr T)).filter (fun m => m ∈ Finset.Ioc 0 ⌊M / k⌋₊),
            ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 := (Finset.sum_filter _ _).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (Finset.mem_filter.mp hm).2)
            (fun m _ _ => hnn m)
  exact (Finset.sum_le_sum hk).trans (ReflectedPackets.gamma_spacing_sum (D.S T) ⌊ymol D.θ T⌋₊ hM hT)

theorem term_le (w : Weight) (D : Data) {T W CG M : ℝ} (hT : 0 < T) (hW : 0 ≤ W) (hCG : 0 ≤ CG)
    {k m p : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hp : 0 < p) (hpM : 2 * (p:ℝ) ≤ M) (hne : m * k ≠ p)
    (hcc : |cc D T k m p| ≤ W)
    (hG : ‖Gam w T ((m:ℝ) * k / p)‖
      ≤ CG * T / (1 + T ^ 2 * Real.log ((m:ℝ) * k / p) ^ 2) + CG / T) :
    ‖ccs D T k m p * Gam w T ((m:ℝ) * k / p)‖ ≤
      W * CG * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      + W * CG * (1 / Real.log 2 ^ 2 + 1) / T * (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m))) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hdR : (0:ℝ) < (m:ℝ) * k := mul_pos hmR hkR
  have hdne : (p:ℝ) ≠ (m:ℝ) * k := by
    intro h; apply hne; exact_mod_cast h.symm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hspos : 0 < Real.sqrt ((m:ℝ) * k * p) := Real.sqrt_pos.mpr (by positivity)
  have hB : 1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)) = 1 / Real.sqrt ((m:ℝ) * k * p) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr hmR
    have : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos.mpr hkR
    have : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr hpR
    field_simp
  have hccs : ‖ccs D T k m p‖ = |cc D T k m p| / Real.sqrt ((m:ℝ) * k * p) := by
    unfold ccs; rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hspos]
  rw [hB, norm_mul, hccs]
  set s := Real.sqrt ((m:ℝ) * k * p) with hs
  set ℓ := Real.log ((m:ℝ) * k / p) with hℓ
  have hden : 0 < 1 + T ^ 2 * ℓ ^ 2 := by positivity
  have h1 : |cc D T k m p| / s * ‖Gam w T ((m:ℝ) * k / p)‖
      ≤ W / s * (CG * T / (1 + T ^ 2 * ℓ ^ 2) + CG / T) := by
    have hG0 : 0 ≤ ‖Gam w T ((m:ℝ) * k / p)‖ := norm_nonneg _
    have : |cc D T k m p| / s ≤ W / s := div_le_div_of_nonneg_right hcc hspos.le
    exact mul_le_mul this hG (norm_nonneg _) (div_nonneg hW hspos.le)
  refine h1.trans ?_
  have hind0 : 0 ≤ (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0) := by
    split_ifs <;> positivity
  have hWC : 0 ≤ W * CG := mul_nonneg hW hCG
  have hc1 : 1 ≤ 1 / Real.log 2 ^ 2 + 1 := by have : 0 ≤ 1 / Real.log 2 ^ 2 := by positivity
                                              linarith
  by_cases hnear : (p:ℝ) ≤ 2 * ((m:ℝ) * k) ∧ (m:ℝ) * k ≤ 2 * p
  · have hgn := ReflectedPackets.gamma_near hdR hpR hT hnear.1 hnear.2 hdne
    rw [← Real.log_div hdR.ne' hpR.ne', ← hℓ, ← hs] at hgn
    have hmem : m ∈ Finset.Ioc 0 ⌊M / k⌋₊ := by
      refine Finset.mem_Ioc.mpr ⟨hm, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hkR]; linarith [hnear.2]
    rw [if_pos hmem]
    have e1 : W / s * (CG * T / (1 + T ^ 2 * ℓ ^ 2) + CG / T)
        = W * CG * (T / (s * (1 + (T * ℓ) ^ 2))) + W * CG / T * (1 / s) := by
      field_simp
    have e2 : W * CG * 8 * (((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2))
        = W * CG * (8 * ((m:ℝ) * k) / (T * ((p:ℝ) - (m:ℝ) * k) ^ 2)) := by
      push_cast; field_simp
    rw [e1, e2]
    have h3 : W * CG / T * (1 / s) ≤ W * CG * (1 / Real.log 2 ^ 2 + 1) / T * (1 / s) := by
      have : 0 ≤ W * CG / T * (1 / s) := by positivity
      calc W * CG / T * (1 / s) = 1 * (W * CG / T * (1 / s)) := by ring
        _ ≤ (1 / Real.log 2 ^ 2 + 1) * (W * CG / T * (1 / s)) := mul_le_mul_of_nonneg_right hc1 this
        _ = _ := by ring
    exact add_le_add (mul_le_mul_of_nonneg_left hgn hWC) h3
  · have hfar : Real.log 2 ≤ |ℓ| := by
      rcases not_and_or.mp hnear with h | h
      · push Not at h
        have hx : (m:ℝ) * k / p ≤ 1 / 2 := by
          rw [div_le_iff₀ hpR]; linarith
        have hl : ℓ ≤ Real.log (1 / 2) := Real.log_le_log (by positivity) hx
        rw [one_div, Real.log_inv] at hl
        exact le_trans (by linarith) (neg_le_abs ℓ)
      · push Not at h
        have hx : 2 ≤ (m:ℝ) * k / p := by
          rw [le_div_iff₀ hpR]; linarith
        have hl : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) hx
        exact le_trans hl (le_abs_self ℓ)
    have hsq : Real.log 2 ^ 2 ≤ ℓ ^ 2 := by
      rw [← sq_abs ℓ]; exact pow_le_pow_left₀ hlog2.le hfar 2
    have hT2 : T ^ 2 * Real.log 2 ^ 2 ≤ 1 + T ^ 2 * ℓ ^ 2 := by nlinarith [sq_nonneg T]
    have h4 : CG * T / (1 + T ^ 2 * ℓ ^ 2) ≤ CG * (1 / Real.log 2 ^ 2) / T := by
      rw [div_le_iff₀ hden]
      have : CG * (1 / Real.log 2 ^ 2) / T * (1 + T ^ 2 * ℓ ^ 2)
          ≥ CG * (1 / Real.log 2 ^ 2) / T * (T ^ 2 * Real.log 2 ^ 2) :=
        mul_le_mul_of_nonneg_left hT2 (by positivity)
      have e : CG * (1 / Real.log 2 ^ 2) / T * (T ^ 2 * Real.log 2 ^ 2) = CG * T := by
        field_simp
      linarith
    have h5 : W / s * (CG * T / (1 + T ^ 2 * ℓ ^ 2) + CG / T)
        ≤ W / s * (CG * (1 / Real.log 2 ^ 2) / T + CG / T) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hW hspos.le)
    have e3 : W / s * (CG * (1 / Real.log 2 ^ 2) / T + CG / T)
        = W * CG * (1 / Real.log 2 ^ 2 + 1) / T * (1 / s) := by
      field_simp
    have h6 : 0 ≤ W * CG * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
        ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0) := mul_nonneg (by positivity) hind0
    linarith

end GammaAux

theorem norm_GoffV_le (w : Weight) (D : Data) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖GoffV w D T‖ ≤ C * T ^ (1/4 : ℝ) * Real.log T ^ 3 := by
  obtain ⟨T₁, hT₁⟩ := GamV_diag w D
  obtain ⟨CG, TG, hG⟩ := norm_Gam_near w
  obtain ⟨MP, hMP1, hMP⟩ := D.exists_MP
  obtain ⟨Mf, hMf1, hMf⟩ := D.exists_Mf
  obtain ⟨T₂, hT₂1, hT₂⟩ := GammaAux.kappa_lt_gap D w.kappa
  set CG' := max CG 0 with hCG'
  have hCG'0 : 0 ≤ CG' := le_max_right _ _
  set c₀ : ℝ := 1 / Real.log 2 ^ 2 + 1 with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  refine ⟨MP * Mf * CG' * 3 * (1152 + 16 * c₀), max (max T₁ TG) (max T₂ 3), fun T hT => ?_⟩
  have hTa : max T₁ TG ≤ T := le_trans (le_max_left _ _) hT
  have hTb : max T₂ 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT1' : T ≥ T₁ := le_trans (le_max_left _ _) hTa
  have hTG : T ≥ TG := le_trans (le_max_right _ _) hTa
  have hT2' : T ≥ T₂ := le_trans (le_max_left _ _) hTb
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hTb
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  set L := Real.log T with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hT0]; linarith [Real.exp_one_lt_d9]
  set q := T ^ (1/4 : ℝ) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow hT1.le (by norm_num)
  have hX0 : 0 < Xtr T := by unfold Xtr; positivity
  set W := MP * (3 * L) * Mf with hW
  have hW0 : 0 ≤ W := by positivity
  set M := 2 * T ^ D.s₀ with hM
  have hM0 : 0 ≤ M := by positivity
  rw [hT₁ T hT1']

  have hpt : ∀ p ∈ D.S T, ∀ k ∈ Krange D.θ T, ∀ m ∈ Mrange (Xtr T),
      ‖(if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖ ≤
      W * CG' * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      + W * CG' * c₀ / T * (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m))) := by
    intro p hp k hk m hm
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    obtain ⟨hpp, hpT⟩ := GammaAux.mem_S hT0.le hp
    have hind0 : 0 ≤ (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
        ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0) := by
      split_ifs <;> positivity
    by_cases hmk : m * k = p
    · rw [if_pos hmk, norm_zero]; positivity
    · rw [if_neg hmk]
      have hcc : |cc D T k m p| ≤ W := by
        unfold cc
        rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ _)]
        have hb := abs_b_le D (fun x hx => (hMP x hx).1) hT1 hk
        have hv := (abs_v_le D (fun x hx => (hMf x hx).1) hT1 p).2
        have hd : dco (Xtr T) m ≤ 3 * L :=
          (dco_le_log_two_mul hX0.le hm).trans (S1Aux.log_two_Xtr_le (by linarith))
        exact mul_le_mul (mul_le_mul hb hd (dco_nonneg _ _) (by linarith)) hv (abs_nonneg _)
          (by positivity)
      have hκ : w.kappa < T * |Real.log ((m:ℝ) * k / p)| := by
        have hN : 0 < m * k := by positivity
        have h1 : w.kappa * ((p:ℝ) + 1) < T := by
          have := hT₂ T hT2'
          have := w.kappa_pos
          nlinarith
        have := GammaAux.kappa_lt_mul_log hT0 hpp.pos hN (Ne.symm hmk) h1
        rwa [Nat.cast_mul] at this
      have hxpos : 0 < (m:ℝ) * k / p := by
        have : (0:ℝ) < m := by exact_mod_cast hm1
        have : (0:ℝ) < k := by exact_mod_cast hk1
        have : (0:ℝ) < p := by exact_mod_cast hpp.pos
        positivity
      have hGb := hG T hTG _ hxpos hκ
      have hGb' : ‖Gam w T ((m:ℝ) * k / p)‖
          ≤ CG' * T / (1 + T ^ 2 * Real.log ((m:ℝ) * k / p) ^ 2) + CG' / T := by
        refine hGb.trans (add_le_add ?_ ?_)
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0.le)
            (by positivity)
        · exact div_le_div_of_nonneg_right (le_max_left _ _) hT0.le
      have hpM : 2 * (p:ℝ) ≤ M := by rw [hM]; linarith
      exact GammaAux.term_le w D hT0 hW0 hCG'0 hk1 hm1 hpp.pos hpM hmk hcc hGb'

  have hnear := GammaAux.near_sum D hT0 hM0
  have hfar := GammaAux.far_sum D hT1.le
  have hM2 : M ^ 2 / T ≤ 4 := by
    have h1 : (T ^ D.s₀) ^ 2 ≤ T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
      calc T ^ (D.s₀ * ((2:ℕ):ℝ)) ≤ T ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hT1.le (by push_cast; linarith [D.hs'])
        _ = T := Real.rpow_one T
    rw [div_le_iff₀ hT0, hM]; nlinarith
  have hlogK : 1 + Real.log (⌊ymol D.θ T⌋₊ : ℕ) ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos ⌊ymol D.θ T⌋₊ with h | h
    · rw [h]; simp; linarith
    · have hK : ((⌊ymol D.θ T⌋₊ : ℕ) : ℝ) ≤ T := by
        refine (Nat.floor_le (by unfold ymol; positivity)).trans ?_
        unfold ymol
        calc T ^ D.θ ≤ T ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith [D.hθ'])
          _ = T := Real.rpow_one T
      have := Real.log_le_log (by exact_mod_cast h) hK
      linarith
  have hlogK0 : 0 ≤ 1 + Real.log (⌊ymol D.θ T⌋₊ : ℕ) := by
    have := Real.log_natCast_nonneg ⌊ymol D.θ T⌋₊; linarith
  unfold tri
  calc ‖∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
          (if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖
      ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
          ‖(if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
          (W * CG' * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
            ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
          + W * CG' * c₀ / T * (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)))) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk =>
          Finset.sum_le_sum fun m hm => hpt p hp k hk m hm
    _ = W * CG' * 8 * (∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
          (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0))
        + W * CG' * c₀ / T * (∑ p ∈ D.S T, ∑ k ∈ Krange D.θ T, ∑ m ∈ Mrange (Xtr T),
          (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)))) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ W * CG' * 8 * (18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.θ T⌋₊ : ℕ)))
        + W * CG' * c₀ / T * (16 * q * T) := by
        gcongr
    _ ≤ W * CG' * 8 * (18 * 4 * (2 * L)) + W * CG' * c₀ / T * (16 * q * T) := by
        have hfac : 18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.θ T⌋₊ : ℕ)) ≤ 18 * 4 * (2 * L) := by
          calc 18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.θ T⌋₊ : ℕ))
              = 18 * (M ^ 2 / T) * (1 + Real.log (⌊ymol D.θ T⌋₊ : ℕ)) := by ring
            _ ≤ 18 * 4 * (2 * L) := by gcongr
        exact add_le_add_left (mul_le_mul_of_nonneg_left hfac (by positivity)) _
    _ = MP * Mf * CG' * 3 * (1152 * L ^ 2 + 16 * c₀ * (q * L)) := by
        rw [hW]; field_simp; ring
    _ ≤ MP * Mf * CG' * 3 * (1152 * (q * L ^ 3) + 16 * c₀ * (q * L ^ 3)) := by
        have hL2 : L ^ 2 ≤ q * L ^ 3 := by
          have h1 : L ^ 2 ≤ L ^ 3 := by nlinarith [sq_nonneg L]
          have h2 : L ^ 3 ≤ q * L ^ 3 := by nlinarith [pow_pos (by linarith : (0:ℝ) < L) 3]
          linarith
        have hL3 : q * L ≤ q * L ^ 3 := by
          have : L ≤ L ^ 3 := by nlinarith [sq_nonneg L]
          exact mul_le_mul_of_nonneg_left this (by linarith)
        gcongr
    _ = MP * Mf * CG' * 3 * (1152 + 16 * c₀) * T ^ (1/4 : ℝ) * Real.log T ^ 3 := by
        rw [← hq, ← hL]; ring

end LowBand
end
end Src_LowBand_Gamma

section Src_LowBand_PoissonAux1

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand.PoissonAux

theorem mem_S {D : Data} {T : ℝ} (hT : 0 ≤ T) {p : ℕ} (hp : p ∈ D.S T) :
    1 ≤ p ∧ (p : ℝ) ≤ T ^ D.s₀ := by
  have h : p ∈ Krange D.s₀ T := (Finset.mem_filter.mp hp).1
  exact ⟨one_le_of_mem_Krange h, le_of_mem_Krange hT h⟩

theorem rpow_le_self' {T a : ℝ} (hT : 1 ≤ T) (ha : a ≤ 1) : T ^ a ≤ T :=
  (Real.rpow_le_rpow_of_exponent_le hT ha).trans_eq (Real.rpow_one T)

theorem tsum_sub_le_of_finite {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n) {I L : ℕ → ℤ → ℂ}
    (hI : ∀ n, lam n ≠ 0 → Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else I n j))
    (hL : ∀ n, lam n ≠ 0 → Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else L n j))
    (hfin : ∃ N0 : ℕ, ∀ n, N0 < n → ∀ j, I n j = 0)
    {B : ℝ} (hB : ∀ (N : Finset ℕ) (J : Finset ℤ), (∀ j ∈ J, j ≠ 0) →
      ∑ n ∈ N, lam n * ∑ j ∈ J, ‖I n j - L n j‖ ≤ B) :
    ‖(∑' n : ℕ, (lam n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else I n j)
      - ∑' n : ℕ, (lam n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else L n j‖ ≤ B := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ → ℝ, f = fun n j =>
      ‖(if j = 0 then (0 : ℂ) else I n j) - (if j = 0 then (0 : ℂ) else L n j)‖ := ⟨_, rfl⟩
  have hf0 : ∀ n j, 0 ≤ f n j := fun n j => by rw [hf]; exact norm_nonneg _

  have hpart : ∀ (N : Finset ℕ) (J : Finset ℤ), ∑ n ∈ N, lam n * ∑ j ∈ J, f n j ≤ B := by
    intro N J
    have hJ : ∀ n, ∑ j ∈ J, f n j = ∑ j ∈ J.filter (fun j => j ≠ 0), ‖I n j - L n j‖ := by
      intro n
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hj : j = 0
      · simp [hf, hj]
      · simp [hf, hj]
    simp only [hJ]
    exact hB N _ (fun j hj => (Finset.mem_filter.mp hj).2)
  have hB0 : 0 ≤ B := by simpa using hpart ∅ ∅

  have hsj : ∀ n, Summable (fun j => lam n * f n j) := by
    intro n
    refine summable_of_sum_le (c := B) (fun j => mul_nonneg (hlam n) (hf0 n j)) (fun J => ?_)
    have h := hpart {n} J
    rw [Finset.sum_singleton, Finset.mul_sum] at h
    exact h
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun n => ∑' j, lam n * f n j := ⟨_, rfl⟩
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    rw [hg]; exact tsum_nonneg (fun j => mul_nonneg (hlam n) (hf0 n j))
  have hgN : ∀ N : Finset ℕ, ∑ n ∈ N, g n ≤ B := by
    intro N
    rw [hg]
    simp only
    rw [← Summable.tsum_finsetSum (fun n _ => hsj n)]
    refine tsum_le_of_sum_le' hB0 (fun J => ?_)
    rw [Finset.sum_comm]
    have h := hpart N J
    simp only [Finset.mul_sum] at h
    exact h
  have hgs : Summable g := summable_of_sum_le hg0 hgN
  have hgB : ∑' n, g n ≤ B := tsum_le_of_sum_le' hB0 hgN

  have hdiff : ∀ n, ‖(lam n : ℂ) * (∑' j : ℤ, if j = 0 then 0 else I n j)
      - (lam n : ℂ) * (∑' j : ℤ, if j = 0 then 0 else L n j)‖ ≤ g n := by
    intro n
    by_cases hl : lam n = 0
    · rw [hl]
      simp only [Complex.ofReal_zero, zero_mul, sub_zero, norm_zero]
      exact hg0 n
    · have hsf : Summable (f n) := by
        have h := (hsj n).mul_left (lam n)⁻¹
        refine h.congr (fun j => ?_)
        field_simp
      rw [← mul_sub, ← (hI n hl).tsum_sub (hL n hl), norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hlam n)]
      have h1 : ‖∑' j : ℤ, ((if j = 0 then (0 : ℂ) else I n j) - (if j = 0 then (0 : ℂ) else L n j))‖
          ≤ ∑' j, f n j := by
        refine norm_tsum_le_tsum_norm ?_ |>.trans_eq ?_
        · rw [hf] at hsf; exact hsf
        · rw [hf]
      calc lam n * ‖∑' j : ℤ, ((if j = 0 then (0 : ℂ) else I n j) - (if j = 0 then (0 : ℂ) else L n j))‖
          ≤ lam n * ∑' j, f n j := mul_le_mul_of_nonneg_left h1 (hlam n)
        _ = g n := by rw [hg]; exact tsum_mul_left.symm

  obtain ⟨N0, hN0⟩ := hfin
  have ha : Summable (fun n : ℕ => (lam n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else I n j) := by
    apply summable_of_ne_finset_zero (s := Finset.range (N0 + 1))
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have h0 : ∀ j : ℤ, (if j = 0 then (0 : ℂ) else I n j) = 0 := fun j => by
      rw [hN0 n (by omega) j, ite_self]
    simp only [h0, tsum_zero, mul_zero]
  have hab : Summable (fun n : ℕ => (lam n : ℂ) * (∑' j : ℤ, if j = 0 then 0 else I n j)
      - (lam n : ℂ) * (∑' j : ℤ, if j = 0 then 0 else L n j)) := Summable.of_norm_bounded hgs hdiff
  have hb : Summable (fun n : ℕ => (lam n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else L n j) :=
    (ha.sub hab).congr (fun n => by ring)
  rw [← ha.tsum_sub hb]
  exact tsum_of_norm_bounded hgs.hasSum hdiff |>.trans hgB

theorem summable_double (w : Weight) {T : ℝ} (hT : 0 < T) {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    Summable (fun q : ℕ × ℕ => ‖((Λ q.1 * Real.log ((q.1 : ℝ) * p / k) : ℝ) : ℂ)‖
      * ‖wtwo w.h T ((((q.2 + 1) * q.1 : ℕ) : ℝ) * p / k)‖) := by
  obtain ⟨C, hC0, hC⟩ := w.h_decay' 4
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hlk : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  set a : ℝ := 2 * π * p / (k * T) with ha
  have ha0 : 0 < a := by positivity
  set K : ℝ := 2 * C * (1 + Real.log p + Real.log k) / a ^ 4 with hK
  have hK0 : 0 ≤ K := by positivity
  have hF : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  have hG : Summable (fun i : ℕ => (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr hF
  have hFG := (hF.mul_of_nonneg hG (fun n => by positivity) (fun i => by positivity)).mul_left K
  refine Summable.of_nonneg_of_le (fun q => by positivity) (fun q => ?_) hFG
  obtain ⟨n, i⟩ := q
  simp only
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [ArithmeticFunction.map_zero, zero_mul, Complex.ofReal_zero, norm_zero]
    positivity
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hi1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
      have : 1 ≤ i + 1 := by omega
      exact_mod_cast this

    have h1 : ‖((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)‖
        ≤ (n : ℝ) ^ 2 * (1 + Real.log p + Real.log k) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have e1 : Λ n ≤ n := ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self hn0.le)
      have e2 : |Real.log ((n : ℝ) * p / k)| ≤ n * (1 + Real.log p + Real.log k) := by
        rw [Real.log_div (by positivity) hk0.ne', Real.log_mul hn0.ne' hp0.ne']
        have hln := Real.log_natCast_nonneg n
        have hln' := Real.log_le_self hn0.le
        have m1 := mul_le_mul_of_nonneg_right hn1 hlp
        have m2 := mul_le_mul_of_nonneg_right hn1 hlk
        rw [abs_le]
        constructor <;> nlinarith
      calc Λ n * |Real.log ((n : ℝ) * p / k)| ≤ n * (n * (1 + Real.log p + Real.log k)) :=
            mul_le_mul e1 e2 (abs_nonneg _) hn0.le
        _ = (n : ℝ) ^ 2 * (1 + Real.log p + Real.log k) := by ring

    have hx : 2 * π * ((((i + 1) * n : ℕ) : ℝ) * p / k) / T = a * (((i + 1 : ℕ) : ℝ) * n) := by
      rw [ha]
      push_cast
      field_simp
    have hpos : 0 < a * (((i + 1 : ℕ) : ℝ) * n) := by positivity
    have hdec : ∀ s : ℝ, |s| = a * (((i + 1 : ℕ) : ℝ) * n) →
        |w.h s| ≤ C / (a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) := by
      intro s hs
      refine (hC s).trans ?_
      rw [hs]
      apply div_le_div_of_nonneg_left hC0 (by positivity)
      calc a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4
          ≤ a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4 := by
            have e : ((i + 1 : ℕ) : ℝ) ^ 2 ≤ ((i + 1 : ℕ) : ℝ) ^ 4 :=
              pow_le_pow_right₀ hi1 (by norm_num)
            gcongr
        _ = (a * (((i + 1 : ℕ) : ℝ) * n)) ^ 4 := by ring
        _ ≤ (1 + a * (((i + 1 : ℕ) : ℝ) * n)) ^ 4 := by
            gcongr
            linarith
    have h2 : ‖wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) * p / k)‖
        ≤ 2 * (C / (a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4)) := by
      refine (Lin1Aux.norm_wtwo_le _ _ _).trans ?_
      have e1 := hdec (-(2 * π * ((((i + 1) * n : ℕ) : ℝ) * p / k) / T))
        (by rw [abs_neg, hx, abs_of_pos hpos])
      have e2 := hdec (2 * π * ((((i + 1) * n : ℕ) : ℝ) * p / k) / T)
        (by rw [hx, abs_of_pos hpos])
      linarith
    calc ‖((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)‖
          * ‖wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) * p / k)‖
        ≤ ((n : ℝ) ^ 2 * (1 + Real.log p + Real.log k))
          * (2 * (C / (a ^ 4 * ((i + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = K * (((n : ℝ) ^ 2)⁻¹ * (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
          rw [hK]
          field_simp

theorem zero_mode_pos (w : Weight) : ∃ C T₀ : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ k p : ℕ, 1 ≤ k → (k:ℝ) ≤ T →
    1 ≤ p → (p:ℝ) ≤ T → ∀ N : Finset ℕ,
      ∑ n ∈ N, Λ n * ‖Iterm1 w T k (n * p) 0‖ ≤ C * Xtr T / (p * T) * Real.log T ^ 2 := by
  obtain ⟨C, T₁, h₁⟩ := norm_Iterm1_zero_le w
  obtain ⟨T₂, h₂⟩ := Iterm1_eq_zero w
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = |C| + 1 := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; positivity
  have hC : C ≤ K := by rw [hKdef]; linarith [le_abs_self C]
  refine ⟨64 * K, max 4 (max T₁ T₂), by positivity, ?_⟩
  intro T hT k p hk hkT hp hpT N
  have hT4 : 4 ≤ T := (le_max_left ..).trans hT
  have hTpos : 0 < T := by linarith
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have hppos : 0 < (p:ℝ) := by exact_mod_cast hp
  have hX : 1 ≤ Xtr T := one_le_Xtr (by linarith)
  have hX0 : 0 < Xtr T := by linarith
  have h4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT4
  have hL1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have : 1 ≤ Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
    linarith
  have hlog4X : Real.log (4 * Xtr T) ≤ 5 / 2 * Real.log T := by
    rw [Real.log_mul (by norm_num) hX0.ne', log_Xtr hTpos]
    linarith
  have hlk : Real.log k ≤ Real.log T := Real.log_le_log hkpos hkT
  have hlk0 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 4 * k * Xtr T / p := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = N.filter (fun n : ℕ => n ∈ Finset.Ioc 0 ⌊R⌋₊) := ⟨_, rfl⟩
  have hz : ∀ n ∈ N, n ∉ S → Λ n * ‖Iterm1 w T k (n * p) 0‖ = 0 := by
    intro n hn hns
    by_cases hn₀ : n = 0
    · simp [hn₀]
    have hnR : R < (n:ℝ) := by
      by_contra! hh
      exact hns (by
        rw [hSdef]
        exact Finset.mem_filter.mpr ⟨hn, Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn₀, Nat.le_floor hh⟩⟩)
    have hnp : 4 * (k:ℝ) * Xtr T < ((n * p : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      rw [hRdef] at hnR
      exact (div_lt_iff₀ hppos).mp hnR
    have he := h₂ T ((le_max_right ..).trans ((le_max_right ..).trans hT)) k (n * p) hk hnp 0
    simp [he]
  have hterm (n : ℕ) (hn : n ∈ S) :
      Λ n * ‖Iterm1 w T k (n * p) 0‖ ≤ (4 * Real.log T) * (K / (k * T) * (4 * Real.log T)) := by
    rw [hSdef] at hn
    have hnr := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).2
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hnr.1
    have hnR : (n:ℝ) ≤ R := (Nat.le_floor_iff hR0).mp hnr.2
    have hnp1 : 1 ≤ n * p := Nat.mul_pos hnr.1 hp
    have hnp0 : (0:ℝ) < ((n * p : ℕ) : ℝ) := by exact_mod_cast hnp1
    have hu : ((n * p : ℕ) : ℝ) / k ≤ 4 * Xtr T := by
      rw [div_le_iff₀ hkpos, Nat.cast_mul]
      rw [hRdef] at hnR
      linarith only [(le_div_iff₀ hppos).mp hnR]
    have hlogu : Real.log (((n * p : ℕ) : ℝ) / k) ≤ 5 / 2 * Real.log T :=
      (Real.log_le_log (div_pos hnp0 hkpos) hu).trans hlog4X
    have hlognp : 0 ≤ Real.log ((n * p : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hdiv : Real.log (((n * p : ℕ) : ℝ) / k) = Real.log ((n * p : ℕ) : ℝ) - Real.log k :=
      Real.log_div hnp0.ne' hkpos.ne'
    have habs : |Real.log (((n * p : ℕ) : ℝ) / k)| ≤ 5 / 2 * Real.log T := by
      rw [abs_le]; constructor <;> linarith
    have hnnp : (n:ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp
    have hwgt : Λ n ≤ 4 * Real.log T := by
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      have := Real.log_le_log hn₀ hnnp
      linarith
    have he := h₁ T ((le_max_left ..).trans ((le_max_right ..).trans hT)) k (n * p) hk hnp1
    apply mul_le_mul hwgt (he.trans _) (norm_nonneg _) (by linarith)
    exact mul_le_mul (div_le_div_of_nonneg_right hC (by positivity)) (by linarith)
      (by positivity) (by positivity)
  have hsub : S ⊆ Finset.Ioc 0 ⌊R⌋₊ := fun n hn => by
    rw [hSdef] at hn; exact (Finset.mem_filter.mp hn).2
  have hcard : (S.card:ℝ) ≤ R := by
    have hh := Finset.card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at hh
    exact (show (S.card:ℝ) ≤ ⌊R⌋₊ by exact_mod_cast hh).trans (Nat.floor_le hR0)
  have hSN : S ⊆ N := fun n hn => by rw [hSdef] at hn; exact (Finset.mem_filter.mp hn).1
  rw [← Finset.sum_subset hSN hz]
  have hL0 : 0 ≤ Real.log T := by linarith
  calc
    _ ≤ ∑ _n ∈ S, (4 * Real.log T) * (K / (k * T) * (4 * Real.log T)) := Finset.sum_le_sum hterm
    _ = (S.card:ℝ) * ((4 * Real.log T) * (K / (k * T) * (4 * Real.log T))) := by simp
    _ ≤ R * ((4 * Real.log T) * (K / (k * T) * (4 * Real.log T))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [hRdef]; field_simp; ring

theorem linearization_pos (w : Weight) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∃ C T₀ : ℝ, 0 < C ∧ ∀ T ≥ T₀, ∀ k p : ℕ, 1 ≤ k → (k:ℝ) ≤ T → 1 ≤ p → (p:ℝ) ≤ T →
      2 ≤ (k:ℝ) * T / p → ∀ (N : Finset ℕ) (J : Finset ℤ), (∀ j ∈ J, j ≠ 0) →
      ∑ n ∈ N, Λ n * ∑ j ∈ J, ‖Iterm1 w T k (n * p) j - Lterm1 w T k (n * p) j‖ ≤
        C / k * T ^ (-(1/2):ℝ) * (1 + Real.log T) * ((k:ℝ) * T / p) ^ (1 + ε) *
          Real.log ((k:ℝ) * T / p) := by
  obtain ⟨C₀, T₀, h₀⟩ := Iterm1_sub_Lterm1_le w
  obtain ⟨C₁, h₁⟩ := major1_le hε hε'
  let K := |C₀| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hC₀ : C₀ ≤ K := by dsimp [K]; linarith [le_abs_self C₀]
  refine ⟨K * (|C₁| + 1), max 2 T₀, by positivity, ?_⟩
  intro T hT k p hk hkT hp hpT hS N J hJ
  have hT₂ : 2 ≤ T := (le_max_left ..).trans hT
  have hTpos : 0 < T := by linarith
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have hppos : 0 < (p:ℝ) := by exact_mod_cast hp
  have hlog := Real.log_nonneg (by linarith : 1 ≤ T)
  let S := (k:ℝ) * T / p
  have hSpos : 0 < S := by dsimp [S]; positivity
  let v := fun (n : ℕ) (j : ℤ) =>
    if j = 0 then (0:ℝ) else (1 + |(j:ℝ)| * n / S) ^ (-(3/2):ℝ)
  have hv (n : ℕ) (j : ℤ) : 0 ≤ v n j := by dsimp [v]; split <;> positivity
  let M := fun n : ℕ => Λ n * (|Real.log n| + 1) * ∑' j : ℤ, v n j
  have hM₀ (n : ℕ) : 0 ≤ M n := by
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      (tsum_nonneg (hv n))
  obtain ⟨hM, hMb⟩ := h₁ S hS 1 le_rfl (by rw [Nat.cast_one]; linarith : ((1:ℕ):ℝ) ≤ S)
  simp only [Nat.cast_one, one_mul, div_one] at hM hMb
  change Summable M at hM
  change ∑' n, M n ≤ C₁ * S ^ (1 + ε) * Real.log S at hMb
  let B := K / k * T ^ (-(1/2):ℝ) * (1 + Real.log T)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hn (n : ℕ) : Λ n * (∑ j ∈ J, ‖Iterm1 w T k (n * p) j - Lterm1 w T k (n * p) j‖) ≤ B * M n := by
    by_cases hz : n = 0
    · simp [hz, M]
    have hnpos := Nat.pos_of_ne_zero hz
    have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hnpos
    have hnlog := Real.log_natCast_nonneg n
    have hl : |Real.log (((n * p : ℕ) : ℝ) / k)| + 1 ≤ (1 + Real.log T) * (|Real.log n| + 1) := by
      rw [Real.log_div (by exact_mod_cast (Nat.mul_pos hnpos hp).ne') hkpos.ne', Nat.cast_mul,
        Real.log_mul hn₀.ne' hppos.ne', abs_of_nonneg hnlog]
      have hlp := Real.log_le_log hppos hpT
      have hlk := Real.log_le_log hkpos hkT
      have hlp0 := Real.log_natCast_nonneg p
      have hlk0 := Real.log_natCast_nonneg k
      have habs : |Real.log n + Real.log p - Real.log k| ≤ Real.log n + Real.log T := by
        rw [abs_le]; constructor <;> linarith
      nlinarith [mul_nonneg hlog hnlog]
    obtain ⟨Cj, hj⟩ := tsum_major_j hε hε'
    have hsj := (hj ((n:ℝ) / S) (div_pos hn₀ hSpos)).1
    have has : Summable (v n) := hsj.congr (fun j => by simp [v, mul_div_assoc])
    have hjbound (j : ℤ) (hjJ : j ∈ J) :
        ‖Iterm1 w T k (n * p) j - Lterm1 w T k (n * p) j‖ ≤ B * (|Real.log n| + 1) * v n j := by
      have he := h₀ T ((le_max_right ..).trans hT) k (n * p) hk
        (Nat.mul_pos hnpos hp) j (hJ j hjJ)
      have hv' : 1 + |(j:ℝ)| * ((n * p : ℕ) : ℝ) / (k * T) = 1 + |(j:ℝ)| * n / S := by
        dsimp [S]; push_cast; field_simp
      rw [hv'] at he
      have h := mul_le_mul (div_le_div_of_nonneg_right hC₀ hkpos.le) hl (by positivity) (by positivity)
      dsimp [v]
      rw [if_neg (hJ j hjJ)]
      exact he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
        (by positivity)).trans_eq (by dsimp [B]; ring))
    have hsum : (∑ j ∈ J, ‖Iterm1 w T k (n * p) j - Lterm1 w T k (n * p) j‖) ≤
        B * (|Real.log n| + 1) * ∑' j, v n j := (Finset.sum_le_sum hjbound).trans (by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (has.sum_le_tsum J (fun j _ => hv n j)) (by positivity))
    exact (mul_le_mul_of_nonneg_left hsum ArithmeticFunction.vonMangoldt_nonneg).trans_eq
      (by dsimp [M]; ring)
  calc
    _ ≤ ∑ n ∈ N, B * M n := Finset.sum_le_sum (fun n _ => hn n)
    _ ≤ B * (C₁ * S ^ (1 + ε) * Real.log S) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hM.sum_le_tsum N (fun n _ => hM₀ n)).trans hMb) hB
    _ ≤ B * ((|C₁| + 1) * S ^ (1 + ε) * Real.log S) := by
      have hslog := Real.log_nonneg (show 1 ≤ S by linarith)
      gcongr
      linarith [le_abs_self C₁]
    _ = _ := by dsimp [B, S]; ring

end LowBand.PoissonAux
end
end Src_LowBand_PoissonAux1

section Src_LowBand_Poisson

noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real

namespace LowBand

theorem ReflV_eq (w : Weight) (D : Data) : ∃ T₀ : ℝ, ∀ T ≥ T₀, ReflV w D T = J0V w D T + JneV w D T := by
  obtain ⟨T₂, hT₂⟩ := Iterm1_eq_zero w
  refine ⟨max 1 T₂, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hTT₂ : T₂ ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  unfold ReflV J0V JneV tri pois
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp1 : 1 ≤ p := (PoissonAux.mem_S hT0.le hp).1
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hcore := PO.sum_tsum_poisson_split (M := Mrange (Xtr T)) (fun m => (dco (Xtr T) m : ℂ))
      (fun n => (Λ n : ℂ))
      (fun m n => ((1 / Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)) : ℝ) : ℂ)
        * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n * p : ℕ) : ℝ)))))
      (fun n j => Iterm1 w T k (n * p) j) ?_ ?_ ?_
  · beta_reduce
    rw [← mul_add, ← hcore, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    have hlog : (m : ℝ) * k / ((p : ℝ) * n) = (m : ℝ) * k / ((n * p : ℕ) : ℝ) := by
      push_cast; ring
    have hsq : Real.sqrt ((m : ℝ) * k * p) * Real.sqrt n
        = Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      push_cast
      ring
    have hreal : D.b T k * dco (Xtr T) m * D.v T p / Real.sqrt ((m : ℝ) * k * p)
          * (Λ n / Real.sqrt n)
        = D.v T p * (D.b T k * (dco (Xtr T) m
          * (Λ n * (1 / Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)))))) := by
      rw [div_mul_div_comm, hsq]
      ring
    rw [hlog]
    unfold ccs cc
    calc _ = ((D.b T k * dco (Xtr T) m * D.v T p / Real.sqrt ((m : ℝ) * k * p)
            * (Λ n / Real.sqrt n) : ℝ) : ℂ)
          * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n * p : ℕ) : ℝ)))) := by
          push_cast; ring
      _ = _ := by rw [hreal]; push_cast; ring
  ·
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    apply summable_of_ne_finset_zero
      (s := Finset.range (⌊(m : ℝ) * k * Real.exp (w.kappa / T)⌋₊ + 1))
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hn' : (m : ℝ) * k * Real.exp (w.kappa / T) < n :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hn)
    have hnp : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
    have hnp' : (m : ℝ) * k * Real.exp (w.kappa / T) < ((n * p : ℕ) : ℝ) := hn'.trans_le hnp
    have hn0 : (0 : ℝ) < ((n * p : ℕ) : ℝ) := lt_trans (by positivity) hnp'
    have hz : w.k (T * Real.log ((m : ℝ) * k / ((n * p : ℕ) : ℝ))) = 0 := by
      refine PO.bump_log_eq_zero (Bump.ofWeight w) hT0 (by positivity) (Or.inl ?_)
      rw [div_lt_iff₀ hn0, Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
      exact hnp'
    simp only [hz, mul_zero]
  · intro n hn
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at hn
      · exact h
    exact S1main_inner w hT1 hk1 (n := n * p) (Nat.mul_pos hn1 hp1)
  · refine ⟨⌊4 * (k : ℝ) * Xtr T⌋₊, fun n hn j => ?_⟩
    have h1 : 4 * (k : ℝ) * Xtr T < n := Nat.lt_of_floor_lt hn
    have h2 : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
    exact hT₂ T hTT₂ k (n * p) hk1 (h1.trans_le h2) j

theorem norm_J0V_le (w : Weight) (D : Data) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖J0V w D T‖ ≤ C * T ^ (1/2 + D.θ) * Real.log T ^ 2 := by
  obtain ⟨C₀, T₀, hC₀, h₀⟩ := PoissonAux.zero_mode_pos w
  obtain ⟨T₂, h₂⟩ := Iterm1_eq_zero w
  obtain ⟨Ck, hCk⟩ := sums_k D
  obtain ⟨Cp, Tp, hCp⟩ := sums_p D 1 one_pos
  refine ⟨C₀ * max Ck 0 * max Cp 0, max (max 2 T₀) (max T₂ Tp), fun T hT => ?_⟩
  have hT2 : 2 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTT₀ : T₀ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTTp : Tp ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hθ1 : D.θ ≤ 1 := by linarith [D.hθ']
  have hs1 : D.s₀ ≤ 1 := by linarith [D.hs']
  have hCk0 : 0 ≤ max Ck 0 := le_max_right _ _
  have hCp0 : 0 ≤ max Cp 0 := le_max_right _ _
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C₀ * T ^ (1/2 : ℝ) * Real.log T ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity

  have hpk : ∀ p ∈ D.S T, ∀ k ∈ Krange D.θ T,
      ‖∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ ≤ A / p := by
    intro p hp k hk
    obtain ⟨hp1, hpT⟩ := PoissonAux.mem_S hT0.le hp
    have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
    have hkT : (k : ℝ) ≤ T := (le_of_mem_Krange hT0.le hk).trans (PoissonAux.rpow_le_self' hT1 hθ1)
    have hpT' : (p : ℝ) ≤ T := hpT.trans (PoissonAux.rpow_le_self' hT1 hs1)
    have hppos : (0:ℝ) < p := by exact_mod_cast hp1
    have hzero : ∀ n ∉ Finset.range (⌊4 * (k : ℝ) * Xtr T⌋₊ + 1),
        (Λ n : ℂ) * Iterm1 w T k (n * p) 0 = 0 := by
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have h1 : 4 * (k : ℝ) * Xtr T < n := Nat.lt_of_floor_lt (by omega)
      have h2 : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
      rw [h₂ T hTT₂ k (n * p) hk1 (h1.trans_le h2) 0, mul_zero]
    rw [tsum_eq_sum hzero]
    refine (norm_sum_le _ _).trans ?_
    have hb := h₀ T hTT₀ k p hk1 hkT hp1 hpT' (Finset.range (⌊4 * (k : ℝ) * Xtr T⌋₊ + 1))
    have heq : ∀ n : ℕ, ‖(Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ = Λ n * ‖Iterm1 w T k (n * p) 0‖ := by
      intro n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simp only [heq]
    refine hb.trans (le_of_eq ?_)
    rw [hA, Lin1Aux.Xtr_eq hT0]
    field_simp

  have hks : ∑ k ∈ Krange D.θ T, |D.b T k| ≤ max Ck 0 * T ^ D.θ :=
    (hCk T hT2).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _))
  have hp : ∀ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, (D.b T k : ℂ) *
      ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖
        ≤ |D.v T p| / p * (A * (max Ck 0 * T ^ D.θ)) := by
    intro p hp
    have hppos : (0:ℝ) < p := by exact_mod_cast (PoissonAux.mem_S hT0.le hp).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hk : ‖∑ k ∈ Krange D.θ T, (D.b T k : ℂ) * ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖
        ≤ (∑ k ∈ Krange D.θ T, |D.b T k|) * (A / p) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hpk p hp k hk) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_right hks (by positivity)))
      (abs_nonneg _)).trans_eq ?_
    ring
  unfold J0V pois
  beta_reduce
  calc _ ≤ ∑ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, (D.b T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, |D.v T p| / p * (A * (max Ck 0 * T ^ D.θ)) := Finset.sum_le_sum hp
    _ = (∑ p ∈ D.S T, |D.v T p| / p) * (A * (max Ck 0 * T ^ D.θ)) := by rw [Finset.sum_mul]
    _ ≤ max Cp 0 * (A * (max Ck 0 * T ^ D.θ)) :=
        mul_le_mul_of_nonneg_right ((hCp T hTTp).1.trans (le_max_left _ _)) (by positivity)
    _ = C₀ * max Ck 0 * max Cp 0 * T ^ (1/2 + D.θ) * Real.log T ^ 2 := by
        rw [hA, Real.rpow_add hT0]
        ring

theorem norm_JneV_sub_LsumV_le (w : Weight) (D : Data) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖JneV w D T - LsumV w D T‖ ≤ C * T ^ (7/8 + D.θ/4) * Real.log T ^ 2 := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 / 2 - D.θ) / 2 := ⟨_, rfl⟩
  have hθ0 := D.hθ
  have hθ1 := D.hθ'
  have hs1 := D.hs'
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 / 2 := by rw [hε]; linarith
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := PoissonAux.linearization_pos w hε0 hε1
  obtain ⟨T₂, h₂⟩ := Iterm1_eq_zero w
  obtain ⟨Ck, hCk⟩ := sums_k D
  obtain ⟨Cp, Tp, hCp⟩ := sums_p D ε hε0
  refine ⟨4 * C₁ * max Ck 0 * max Cp 0, max (max 4 T₁) (max T₂ Tp), fun T hT => ?_⟩
  have hT4 : 4 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTT₁ : T₁ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTTp : Tp ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT2 : 2 ≤ T := by linarith
  have hCk0 : 0 ≤ max Ck 0 := le_max_right _ _
  have hCp0 : 0 ≤ max Cp 0 := le_max_right _ _
  have hL1 : 1 ≤ Real.log T := by
    have h4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT4
    have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have : 1 ≤ Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
    linarith
  have hL0 : 0 ≤ Real.log T := by linarith
  have hsq2 : 2 ≤ T ^ (1/2 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 4) hT4 (by norm_num : (0:ℝ) ≤ 1/2)
    have h4 : (4:ℝ) ^ (1/2 : ℝ) = 2 := by
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hsqsq : T ^ (1/2 : ℝ) * T ^ (1/2 : ℝ) = T := by
    rw [← Real.rpow_add hT0]; norm_num
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ,
      Q = C₁ * T ^ (D.θ * ε) * T ^ (1/2 + ε) * (1 + Real.log T) * (2 * Real.log T) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity

  have hpk : ∀ p ∈ D.S T, ∀ k ∈ Krange D.θ T,
      ‖(∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k (n * p) j‖
        ≤ Q * (p : ℝ) ^ (-(1 + ε)) := by
    intro p hp k hk
    obtain ⟨hp1, hpT⟩ := PoissonAux.mem_S hT0.le hp
    have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
    have hkθ : (k : ℝ) ≤ T ^ D.θ := le_of_mem_Krange hT0.le hk
    have hkT : (k : ℝ) ≤ T := hkθ.trans (PoissonAux.rpow_le_self' hT1 (by linarith))
    have hpT' : (p : ℝ) ≤ T := hpT.trans (PoissonAux.rpow_le_self' hT1 (by linarith))
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hp_half : (p : ℝ) ≤ T ^ (1/2 : ℝ) :=
      hpT.trans (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))
    have hS : 2 ≤ (k : ℝ) * T / p := by
      rw [le_div_iff₀ hppos]
      nlinarith [mul_le_mul_of_nonneg_right hsq2 (by positivity : (0:ℝ) ≤ T ^ (1/2 : ℝ)),
        mul_le_mul_of_nonneg_right hk1' hT0.le]
    have hB := h₁ T hTT₁ k p hk1 hkT hp1 hpT' hS
    have hnpos : ∀ n : ℕ, Λ n ≠ 0 → 1 ≤ n := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hn
      · exact h
    have hI : ∀ n : ℕ, Λ n ≠ 0 →
        Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else Iterm1 w T k (n * p) j) := fun n hn =>
      Lin1Aux.summable_ite_ne_zero
        (summable_Iterm1 w hT1 hk1 (n := n * p) (Nat.mul_pos (hnpos n hn) hp1))
    have hL : ∀ n : ℕ, Λ n ≠ 0 →
        Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else Lterm1 w T k (n * p) j) := fun n hn =>
      (tsum_Lterm1 w hT0 hk1 (n := n * p) (Nat.mul_pos (hnpos n hn) hp1)).1
    have hfin : ∃ N0 : ℕ, ∀ n, N0 < n → ∀ j, Iterm1 w T k (n * p) j = 0 := by
      refine ⟨⌊4 * (k : ℝ) * Xtr T⌋₊, fun n hn j => ?_⟩
      have h1 : 4 * (k : ℝ) * Xtr T < n := Nat.lt_of_floor_lt hn
      have h2 : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
      exact h₂ T hTT₂ k (n * p) hk1 (h1.trans_le h2) j
    have hdiff := PoissonAux.tsum_sub_le_of_finite (lam := fun n => Λ n)
      (I := fun n j => Iterm1 w T k (n * p) j) (L := fun n j => Lterm1 w T k (n * p) j)
      (fun n => ArithmeticFunction.vonMangoldt_nonneg) hI hL hfin hB
    refine hdiff.trans ?_
    have hlogS : Real.log ((k:ℝ) * T / p) ≤ 2 * Real.log T := by
      have h1 : (k:ℝ) * T / p ≤ T * T := by
        rw [div_le_iff₀ hppos]
        nlinarith [mul_le_mul_of_nonneg_right hkT hT0.le,
          mul_le_mul_of_nonneg_left hp1' (by positivity : (0:ℝ) ≤ T * T)]
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hT0.ne' hT0.ne'] at this
      linarith
    have hlogS0 : 0 ≤ Real.log ((k:ℝ) * T / p) := Real.log_nonneg (by linarith)
    have hpow : ((k:ℝ) * T / p) ^ (1 + ε) = k * (k:ℝ) ^ ε * T ^ (1 + ε) * (p:ℝ) ^ (-(1 + ε)) := by
      rw [Real.div_rpow (by positivity) hppos.le, Real.mul_rpow hkpos.le hT0.le,
        Real.rpow_neg hppos.le, Real.rpow_add hkpos, Real.rpow_one]
      ring
    have hkε : (k:ℝ) ^ ε ≤ T ^ (D.θ * ε) := by
      rw [Real.rpow_mul hT0.le]
      exact Real.rpow_le_rpow hkpos.le hkθ hε0.le
    have hTT : T ^ (-(1/2):ℝ) * T ^ (1 + ε) = T ^ (1/2 + ε) := by
      rw [← Real.rpow_add hT0]; congr 1; ring
    have hkk : (k:ℝ) * (k:ℝ)⁻¹ = 1 := mul_inv_cancel₀ hkpos.ne'
    calc C₁ / k * T ^ (-(1/2):ℝ) * (1 + Real.log T) * ((k:ℝ) * T / p) ^ (1 + ε)
          * Real.log ((k:ℝ) * T / p)
        = C₁ * (k:ℝ) ^ ε * (T ^ (-(1/2):ℝ) * T ^ (1 + ε)) * (1 + Real.log T)
          * Real.log ((k:ℝ) * T / p) * (p:ℝ) ^ (-(1 + ε)) := by
          rw [hpow]
          linear_combination (C₁ * (k:ℝ) ^ ε * T ^ (-(1/2):ℝ) * T ^ (1 + ε) * (1 + Real.log T)
            * Real.log ((k:ℝ) * T / p) * (p:ℝ) ^ (-(1 + ε))) * hkk
      _ ≤ C₁ * T ^ (D.θ * ε) * T ^ (1/2 + ε) * (1 + Real.log T) * (2 * Real.log T)
          * (p:ℝ) ^ (-(1 + ε)) := by
          rw [hTT]
          gcongr
      _ = Q * (p:ℝ) ^ (-(1 + ε)) := by rw [hQ]

  have hks : ∑ k ∈ Krange D.θ T, |D.b T k| ≤ max Ck 0 * T ^ D.θ :=
    (hCk T hT2).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _))
  have hp : ∀ p ∈ D.S T,
      ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, (D.b T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, (D.b T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)‖
        ≤ |D.v T p| * (p:ℝ) ^ (-(1 + ε)) * (Q * (max Ck 0 * T ^ D.θ)) := by
    intro p hp
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hk : ‖∑ k ∈ Krange D.θ T, ((D.b T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (D.b T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j))‖
        ≤ (∑ k ∈ Krange D.θ T, |D.b T k|) * (Q * (p:ℝ) ^ (-(1 + ε))) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hpk p hp k hk) (abs_nonneg _)
    have hpe : 0 ≤ (p:ℝ) ^ (-(1 + ε)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    refine (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_right hks (by positivity)))
      (abs_nonneg _)).trans_eq ?_
    ring
  have hexp : D.θ * ε + (1/2 + ε) + D.θ ≤ 7/8 + D.θ/4 := by
    rw [hε]; nlinarith [sq_nonneg (D.θ - 1/2)]
  have hTe : T ^ (D.θ * ε) * T ^ (1/2 + ε) * T ^ D.θ ≤ T ^ (7/8 + D.θ/4) := by
    rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT1 hexp
  have hLL : (1 + Real.log T) * (2 * Real.log T) ≤ 4 * Real.log T ^ 2 := by nlinarith
  unfold JneV LsumV pois
  beta_reduce
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, (D.b T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (D.v T p : ℂ) * ∑ k ∈ Krange D.θ T, (D.b T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1 + ε)) * (Q * (max Ck 0 * T ^ D.θ)) :=
        Finset.sum_le_sum hp
    _ = (∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1 + ε))) * (Q * (max Ck 0 * T ^ D.θ)) := by
        rw [Finset.sum_mul]
    _ ≤ max Cp 0 * (Q * (max Ck 0 * T ^ D.θ)) :=
        mul_le_mul_of_nonneg_right ((hCp T hTTp).2.1.trans (le_max_left _ _)) (by positivity)
    _ = (C₁ * max Ck 0 * max Cp 0) * (T ^ (D.θ * ε) * T ^ (1/2 + ε) * T ^ D.θ)
          * ((1 + Real.log T) * (2 * Real.log T)) := by
        rw [hQ]; ring
    _ ≤ (C₁ * max Ck 0 * max Cp 0) * T ^ (7/8 + D.θ/4) * (4 * Real.log T ^ 2) := by
        gcongr
    _ = 4 * C₁ * max Ck 0 * max Cp 0 * T ^ (7/8 + D.θ/4) * Real.log T ^ 2 := by ring

theorem LsumV_eq_LinVp (w : Weight) (D : Data) {T : ℝ} (hT : 0 < T) : LsumV w D T = LinVp w D T := by
  unfold LsumV LinVp pois
  beta_reduce
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp1 : 1 ≤ p := (PoissonAux.mem_S hT.le hp).1
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hc0 : (fun n : ℕ => ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)) 0 = 0 := by simp
  have h1 : ∑' M : ℕ, (acoefV k p M : ℂ) * wtwo w.h T ((M : ℝ) * p / k)
      = ∑' n : ℕ, ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) * p / k) := by
    rw [← tsum_divisors_mul (c := fun n : ℕ => ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ))
      (W := fun M : ℕ => wtwo w.h T ((M : ℝ) * p / k)) hc0 (PoissonAux.summable_double w hT hk1 hp1)]
    refine tsum_congr fun m => ?_
    unfold acoefV
    rw [Complex.ofReal_sum]
  have h2 : ∀ n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)
      = ((1 / (k : ℝ) : ℝ) : ℂ) * (((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) * p / k)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have hnp1 : 1 ≤ n * p := Nat.mul_pos hn hp1
      rw [(tsum_Lterm1 w hT hk1 hnp1).2]
      have e1 : ∀ i : ℕ, (((i + 1) * (n * p) : ℕ) : ℝ) / k = (((i + 1) * n : ℕ) : ℝ) * p / k := by
        intro i; push_cast; ring
      have e2 : Real.log (((n * p : ℕ) : ℝ) / k) = Real.log ((n : ℝ) * p / k) := by
        rw [Nat.cast_mul]
      simp only [e1, e2]
      push_cast
      ring
  rw [h1, tsum_congr h2, tsum_mul_left]
  push_cast
  ring

end LowBand
end
end Src_LowBand_Poisson
