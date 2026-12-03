/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer036
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_D9_Main

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace AsmAux

theorem norm_dir_le (S : Finset ℕ) (c : ℕ → ℝ) (t : ℝ) :
    ‖∑ n ∈ S, (c n : ℂ) * (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖ ≤ ∑ n ∈ S, |c n| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hne : -(1 / 2 + (t : ℂ) * I) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    rw [Nat.cast_zero, Complex.zero_cpow hne, norm_zero]
    exact zero_le_one
  · rw [Complex.norm_natCast_cpow_of_pos hn]
    have hre : (-(1 / 2 + (t : ℂ) * I)).re = -(1 / 2) := by simp
    rw [hre]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)

theorem summable_cross (hRH : RiemannHypothesis) (w : BHB.Weight) {T : ℝ} (hT : 2 ≤ T)
    (S : Finset ℕ) (c : ℕ → ℝ) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (deriv riemannZeta ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (dirPoly S c ρ)) *
        (w.h ((ρ : ℂ).im / T) : ℂ)) := by
  obtain ⟨C, hC⟩ := BHB.Red.norm_deriv_zeta_le
  refine BHB.Red.summable_zsum_of_poly w hT
    (F := fun s => deriv riemannZeta s * BmolP taper78 θ T s * (starRingEnd ℂ) (dirPoly S c s))
    (M := C * ((∑ k ∈ Krange θ T, |bcoefP taper78 θ T k|) * ∑ n ∈ S, |c n|)) 1 fun ρ => ?_
  have hρ := BHB.Red.zero_eq hRH ρ
  have h := hC (ρ : ℂ).im
  rw [← hρ] at h
  have hB : ‖BmolP taper78 θ T ρ‖ ≤ ∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| := by
    unfold BmolP
    rw [hρ]
    exact norm_dir_le _ _ _
  have hA : ‖dirPoly S c ρ‖ ≤ ∑ n ∈ S, |c n| := by
    unfold dirPoly
    rw [hρ]
    exact norm_dir_le _ _ _
  have hC0 : 0 ≤ C * (1 + |(ρ : ℂ).im|) := (norm_nonneg _).trans h
  show ‖deriv riemannZeta ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (dirPoly S c ρ)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_conj, pow_one]
  calc ‖deriv riemannZeta ρ‖ * ‖BmolP taper78 θ T ρ‖ * ‖dirPoly S c ρ‖
      ≤ C * (1 + |(ρ : ℂ).im|) * (∑ k ∈ Krange θ T, |bcoefP taper78 θ T k|) * ∑ n ∈ S, |c n| :=
        mul_le_mul (mul_le_mul h hB (norm_nonneg _) hC0) hA (norm_nonneg _)
          (mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    _ = C * ((∑ k ∈ Krange θ T, |bcoefP taper78 θ T k|) * ∑ n ∈ S, |c n|) * (1 + |(ρ : ℂ).im|) := by
        ring

theorem rpow_le_TL {C η T : ℝ} (hη : 0 < η) (hT : 3 ≤ T) :
    C * T ^ (1 - η) ≤ |C| * T * Real.log T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hL : 1 ≤ Real.log T := BHB.Red.one_le_log_of_three_le hT
  have h1 : T ^ (1 - η) ≤ T := by
    calc T ^ (1 - η) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one T
  have h0 : 0 ≤ T ^ (1 - η) := Real.rpow_nonneg (by linarith) _
  have hCT : 0 ≤ |C| * T := mul_nonneg (abs_nonneg C) (by linarith)
  calc C * T ^ (1 - η) ≤ |C| * T ^ (1 - η) := mul_le_mul_of_nonneg_right (le_abs_self C) h0
    _ ≤ |C| * T := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    _ ≤ |C| * T * Real.log T := by nlinarith

theorem lin_le_TL {C T : ℝ} (hT : 3 ≤ T) : C * T ≤ |C| * T * Real.log T := by
  have hL : 1 ≤ Real.log T := BHB.Red.one_le_log_of_three_le hT
  have hCT : 0 ≤ |C| * T := mul_nonneg (abs_nonneg C) (by linarith)
  calc C * T ≤ |C| * T := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
    _ ≤ |C| * T * Real.log T := by nlinarith

end AsmAux

end D9
end
end Src_D9_Main

section Src_D9_Constant

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace ConstAux
open MertensAux

def pa : ℕ → List ℝ → ℝ → ℝ
  | _, [], _ => 0
  | n, c :: l, v => c * (v ^ (n + 1) / ((n:ℝ) + 1)) + pa (n + 1) l v

end ConstAux

end D9
end
end Src_D9_Constant

section Src_Distinct855_Main

noncomputable section
open Filter ComplexConjugate ShortProbe ShortProbe.RealResidual ReflectedStrip
open scoped BigOperators

namespace Distinct855

def shiftA : ℝ := 19837/39837

def Phi (T : ℝ) (z : ℂ) : ℝ :=
  phiPoly (shortPrimes T z).re (shortPrimes T z).im ((Kernel.probePsi T z).re + shiftA)
    (Kernel.probePsi T z).im (mollified T z).re (mollified T z).im

end Distinct855
end
end Src_Distinct855_Main

section Src_Distinct67_Basic

open Filter
open scoped BigOperators

noncomputable section

namespace Distinct67

def LL (T : ℝ) : ℝ := Real.log T

def un (T : ℝ) (n : ℕ) : ℝ := Real.log n / Real.log T

def MomentLimit (w : TMA.HeightWeight) (f : ℝ → ℂ → ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
    HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z * f T z) v ∧
    |v - w.kap1 * c * TMA.Dsc T| ≤ ε * TMA.Dsc T

def MomentNonneg (w : TMA.HeightWeight) (f : ℝ → ℂ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
    HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z * f T z) v ∧
    -(ε * TMA.Dsc T) ≤ v

def DistinctBound (κ : ℝ) : Prop :=
  ∀ η > 0, ∃ w : TMA.HeightWeight, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
    HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
      TMA.cw w.h T z * (1 - 1 / (Zeta23.zeroMult z : ℝ))) v ∧
    v ≤ (1 - κ + η) * TMA.Dsc T

def classInd (c : Fin 3) (m : ℕ) : ℝ :=
  match c with
  | 0 => if m = 1 then 1 else 0
  | 1 => if m = 2 then 1 else 0
  | 2 => if 3 ≤ m then 1 else 0

def classMu (c : Fin 3) : ℕ := c.val + 1

def classA (c : Fin 3) : ℝ :=
  match c with
  | 0 => 1
  | 1 => 1 / 2
  | 2 => 0

theorem classInd_eq_zero_of_lt {c : Fin 3} {m : ℕ} (h : m < classMu c) : classInd c m = 0 := by
  fin_cases c <;> simp_all [classInd, classMu] <;> omega

theorem dsc_nonneg_of_one_le {T : ℝ} (hT : 1 ≤ T) : 0 ≤ TMA.Dsc T := by
  unfold TMA.Dsc
  have := Real.log_nonneg hT
  have : (0 : ℝ) ≤ T := by linarith
  positivity

namespace MomentLimit

variable {w : TMA.HeightWeight}

theorem congr {f g : ℝ → ℂ → ℝ} {c : ℝ} (h : ∀ T z, f T z = g T z) (hf : MomentLimit w f c) :
    MomentLimit w g c := by
  intro ε hε
  filter_upwards [hf ε hε] with T ⟨v, hv, hb⟩
  exact ⟨v, by simpa only [h] using hv, hb⟩

theorem add {f g : ℝ → ℂ → ℝ} {a b : ℝ} (hf : MomentLimit w f a) (hg : MomentLimit w g b) :
    MomentLimit w (fun T z => f T z + g T z) (a + b) := by
  intro ε hε
  filter_upwards [hf (ε / 2) (half_pos hε), hg (ε / 2) (half_pos hε)] with T ⟨v, hv, hbv⟩ ⟨u, hu, hbu⟩
  refine ⟨v + u, by simpa only [mul_add] using hv.add hu, ?_⟩
  have : v + u - w.kap1 * (a + b) * TMA.Dsc T =
      (v - w.kap1 * a * TMA.Dsc T) + (u - w.kap1 * b * TMA.Dsc T) := by ring
  rw [this]
  exact (abs_add_le _ _).trans (by linarith)

theorem const_mul {f : ℝ → ℂ → ℝ} {a : ℝ} (c : ℝ) (hf : MomentLimit w f a) :
    MomentLimit w (fun T z => c * f T z) (c * a) := by
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  filter_upwards [hf (ε / (|c| + 1)) (div_pos hε hc), eventually_ge_atTop (1 : ℝ)] with T ⟨v, hv, hb⟩ hT
  refine ⟨c * v, by simpa only [mul_left_comm] using hv.mul_left c, ?_⟩
  have hD := dsc_nonneg_of_one_le hT
  have : c * v - w.kap1 * (c * a) * TMA.Dsc T = c * (v - w.kap1 * a * TMA.Dsc T) := by ring
  rw [this, abs_mul]
  calc |c| * |v - w.kap1 * a * TMA.Dsc T| ≤ |c| * (ε / (|c| + 1) * TMA.Dsc T) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg c)
    _ = (|c| / (|c| + 1)) * (ε * TMA.Dsc T) := by ring
    _ ≤ 1 * (ε * TMA.Dsc T) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_one hc]
        linarith
    _ = ε * TMA.Dsc T := one_mul _

theorem zero : MomentLimit w (fun _ _ => 0) 0 := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  refine ⟨0, by simpa using hasSum_zero, ?_⟩
  simpa using mul_nonneg hε.le (dsc_nonneg_of_one_le hT)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, MomentLimit w (f i) (a i)) :
    MomentLimit w (fun T z => ∑ i ∈ s, f i T z) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : MomentLimit w (fun _ _ => 0) 0)
  | insert b s hb ih =>
    have h := (hf b (Finset.mem_insert_self b s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hb]
    exact h.congr fun T z => by rw [Finset.sum_insert hb]

end MomentLimit

end Distinct67
end
end Src_Distinct67_Basic

section Src_Distinct67_Kernel

open MeasureTheory Filter
open scoped BigOperators

noncomputable section

namespace Distinct67

@[ext] structure Kern where
  f : (r : ℕ) → (Fin r → ℝ) → ℝ

namespace Kern

instance : Zero Kern := ⟨⟨fun _ _ => 0⟩⟩
instance : Add Kern := ⟨fun K L => ⟨fun r u => K.f r u + L.f r u⟩⟩
instance : Neg Kern := ⟨fun K => ⟨fun r u => -K.f r u⟩⟩
instance : Sub Kern := ⟨fun K L => ⟨fun r u => K.f r u - L.f r u⟩⟩
instance : SMul ℕ Kern := ⟨fun n K => ⟨fun r u => n • K.f r u⟩⟩
instance : SMul ℤ Kern := ⟨fun n K => ⟨fun r u => n • K.f r u⟩⟩
instance : SMul ℝ Kern := ⟨fun c K => ⟨fun r u => c * K.f r u⟩⟩

@[simp] theorem zero_f (r : ℕ) (u : Fin r → ℝ) : (0 : Kern).f r u = 0 := rfl
@[simp] theorem add_f (K L : Kern) (r : ℕ) (u : Fin r → ℝ) : (K + L).f r u = K.f r u + L.f r u := rfl
@[simp] theorem neg_f (K : Kern) (r : ℕ) (u : Fin r → ℝ) : (-K).f r u = -K.f r u := rfl
@[simp] theorem sub_f (K L : Kern) (r : ℕ) (u : Fin r → ℝ) : (K - L).f r u = K.f r u - L.f r u := rfl
@[simp] theorem smul_f (c : ℝ) (K : Kern) (r : ℕ) (u : Fin r → ℝ) : (c • K).f r u = c * K.f r u := rfl

theorem f_injective : Function.Injective Kern.f := fun _ _ h => Kern.ext h

instance : AddCommGroup Kern :=
  Function.Injective.addCommGroup Kern.f f_injective rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

def restrict {r : ℕ} (u : Fin r → ℝ) (S : Finset (Fin r)) : Fin S.card → ℝ :=
  fun i => u (S.orderEmbOfFin rfl i)

def star (K L : Kern) : Kern :=
  ⟨fun r u => ∑ S : Finset (Fin r), K.f S.card (restrict u S) * L.f Sᶜ.card (restrict u Sᶜ)⟩

def one : Kern := ⟨fun r _ => if r = 0 then 1 else 0⟩

instance : Mul Kern := ⟨star⟩
instance : One Kern := ⟨one⟩

theorem mul_f (K L : Kern) (r : ℕ) (u : Fin r → ℝ) :
    (K * L).f r u = ∑ S : Finset (Fin r), K.f S.card (restrict u S) * L.f Sᶜ.card (restrict u Sᶜ) := rfl

theorem one_f (r : ℕ) (u : Fin r → ℝ) : (1 : Kern).f r u = if r = 0 then 1 else 0 := rfl

theorem f_congr (K : Kern) {n m : ℕ} (h : n = m) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (huv : ∀ i, v i = u (Fin.cast h i)) : K.f n v = K.f m u := by
  subst h
  congr 1
  funext i
  simpa using huv i

theorem f_restrict_eq (K : Kern) {r n : ℕ} (u : Fin r → ℝ) (S : Finset (Fin r)) (g : Fin n → Fin r)
    (hg : StrictMono g) (hmem : ∀ x, g x ∈ S) (hcard : S.card = n) :
    K.f S.card (restrict u S) = K.f n (u ∘ g) := by
  apply K.f_congr hcard
  intro i
  have hm : StrictMono (fun j : Fin S.card => g (Fin.cast hcard j)) := fun a b hab => hg (by exact hab)
  have h := Finset.orderEmbOfFin_unique (s := S) rfl (fun j => hmem (Fin.cast hcard j)) hm
  simp only [restrict, Function.comp]
  rw [← congrFun h i]

theorem f_restrict_univ (K : Kern) {r : ℕ} (u : Fin r → ℝ) :
    K.f (Finset.univ : Finset (Fin r)).card (restrict u Finset.univ) = K.f r u :=
  K.f_restrict_eq u Finset.univ id strictMono_id (fun x => Finset.mem_univ x) (Finset.card_fin r)

theorem f_restrict_restrict (K : Kern) {r : ℕ} (u : Fin r → ℝ) (S : Finset (Fin r))
    (S' : Finset (Fin S.card)) :
    K.f S'.card (restrict (restrict u S) S') =
      K.f (S'.map (S.orderEmbOfFin rfl).toEmbedding).card
        (restrict u (S'.map (S.orderEmbOfFin rfl).toEmbedding)) := by
  symm
  refine K.f_restrict_eq u _ (fun i => S.orderEmbOfFin rfl (S'.orderEmbOfFin rfl i)) ?_ ?_ (Finset.card_map _)
  · exact (S.orderEmbOfFin rfl).strictMono.comp (S'.orderEmbOfFin rfl).strictMono
  · intro x
    exact Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem _ _ _)

theorem map_compl_eq {r : ℕ} (S : Finset (Fin r)) (S' : Finset (Fin S.card)) :
    (S'ᶜ).map (S.orderEmbOfFin rfl).toEmbedding = S \ S'.map (S.orderEmbOfFin rfl).toEmbedding := by
  rw [Finset.compl_eq_univ_sdiff, Finset.map_sdiff, Finset.map_orderEmbOfFin_univ]

theorem sum_map_univ {β : Type*} [AddCommMonoid β] {r : ℕ} (S : Finset (Fin r)) (F : Finset (Fin r) → β) :
    ∑ S' : Finset (Fin S.card), F (S'.map (S.orderEmbOfFin rfl).toEmbedding) = ∑ A ∈ S.powerset, F A := by
  set e := S.orderEmbOfFin rfl
  have hrange : ∀ x ∈ S, ∃ y, e y = x := by
    intro x hx
    have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  refine Finset.sum_nbij' (fun S' => S'.map e.toEmbedding) (fun A => Finset.univ.filter (fun y => e y ∈ A))
    ?_ ?_ ?_ ?_ ?_
  · intro S' _
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.orderEmbOfFin_mem _ _ _
  · intro A _; exact Finset.mem_univ _
  · intro S' _
    ext y
    simp
  · intro A hA
    rw [Finset.mem_powerset] at hA
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      obtain ⟨y, rfl⟩ := hrange x (hA hx)
      exact ⟨y, hx, rfl⟩
  · intro _ _; rfl

theorem mul_comm' (K L : Kern) : K * L = L * K := by
  ext r u
  simp only [mul_f]
  refine Fintype.sum_equiv (Equiv.mk compl compl compl_compl compl_compl) _ _ (fun S => ?_)
  simp only [Equiv.coe_fn_mk]
  rw [compl_compl]
  ring

theorem one_mul' (K : Kern) : 1 * K = K := by
  ext r u
  rw [mul_f, Finset.sum_eq_single ∅]
  · rw [one_f, if_pos (by simp), _root_.one_mul, Finset.compl_empty, f_restrict_univ]
  · intro S _ hS
    rw [one_f, if_neg (by simpa using hS), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_one' (K : Kern) : K * 1 = K := by rw [mul_comm', one_mul']

theorem mul_assoc' (K L M : Kern) : K * L * M = K * (L * M) := by
  ext r u
  simp only [mul_f, Finset.sum_mul]
  have hL : ∀ S : Finset (Fin r), ∑ S' : Finset (Fin S.card),
      K.f S'.card (restrict (restrict u S) S') * L.f S'ᶜ.card (restrict (restrict u S) S'ᶜ) *
        M.f Sᶜ.card (restrict u Sᶜ) =
      ∑ A ∈ S.powerset, K.f A.card (restrict u A) * L.f (S \ A).card (restrict u (S \ A)) *
        M.f Sᶜ.card (restrict u Sᶜ) := by
    intro S
    rw [← sum_map_univ S (fun A => K.f A.card (restrict u A) * L.f (S \ A).card (restrict u (S \ A)) *
        M.f Sᶜ.card (restrict u Sᶜ))]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [f_restrict_restrict, f_restrict_restrict L, map_compl_eq]
  have hR : ∀ A : Finset (Fin r), ∑ B' : Finset (Fin Aᶜ.card),
      K.f A.card (restrict u A) * (L.f B'.card (restrict (restrict u Aᶜ) B') *
        M.f B'ᶜ.card (restrict (restrict u Aᶜ) B'ᶜ)) =
      ∑ B ∈ Aᶜ.powerset, K.f A.card (restrict u A) * (L.f B.card (restrict u B) *
        M.f (Aᶜ \ B).card (restrict u (Aᶜ \ B))) := by
    intro A
    rw [← sum_map_univ Aᶜ (fun B => K.f A.card (restrict u A) * (L.f B.card (restrict u B) *
        M.f (Aᶜ \ B).card (restrict u (Aᶜ \ B))))]
    refine Finset.sum_congr rfl fun B' _ => ?_
    rw [f_restrict_restrict L, f_restrict_restrict M, map_compl_eq]
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun S _ => hL S), Finset.sum_congr rfl (fun A _ => hR A)]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun A => Finset.univ.filter (fun S => A ⊆ S))
    (fun S A => by simp)]
  refine Finset.sum_congr rfl fun A _ => ?_
  refine Finset.sum_nbij' (fun S => S \ A) (fun B => A ∪ B) ?_ ?_ ?_ ?_ ?_
  · intro S _
    rw [Finset.mem_powerset]
    intro x hx
    simp only [Finset.mem_sdiff] at hx
    simpa using hx.2
  · intro B _
    simp
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.union_sdiff_of_subset hS
  · intro B hB
    rw [Finset.mem_powerset] at hB
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro hx
      refine ⟨Or.inr hx, fun hA => ?_⟩
      have := hB hx
      simp at this
      exact this hA
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have : Aᶜ \ (S \ A) = Sᶜ := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_compl]
      constructor
      · rintro ⟨h1, h2⟩ hS'
        exact h2 ⟨hS', h1⟩
      · intro hx
        exact ⟨fun h => hx (hS h), fun h => hx h.1⟩
    rw [this]
    ring

instance instCommRing : CommRing Kern :=
  { (inferInstance : AddCommGroup Kern) with
    mul := star
    one := one
    left_distrib := fun K L M => by
      ext r u
      simp only [mul_f, add_f, mul_add, Finset.sum_add_distrib]
    right_distrib := fun K L M => by
      ext r u
      simp only [mul_f, add_f, add_mul, Finset.sum_add_distrib]
    zero_mul := fun K => by
      ext r u
      simp [mul_f]
    mul_zero := fun K => by
      ext r u
      simp [mul_f]
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := mul_one'
    mul_comm := mul_comm' }

instance : Module ℝ Kern :=
  Function.Injective.module ℝ (⟨⟨Kern.f, rfl⟩, fun _ _ => rfl⟩ : Kern →+ ((r : ℕ) → (Fin r → ℝ) → ℝ))
    f_injective (fun _ _ => rfl)

instance : Algebra ℝ Kern :=
  Algebra.ofModule
    (fun c K L => by
      ext r u
      simp only [smul_f]
      change (c • K * L).f r u = c * (K * L).f r u
      simp only [mul_f, smul_f, Finset.mul_sum, mul_assoc])
    (fun c K L => by
      ext r u
      simp only [smul_f]
      change (K * (c • L)).f r u = c * (K * L).f r u
      simp only [mul_f, smul_f, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

def dilate (ψ : ℝ) (K : Kern) : Kern := ⟨fun r u => ψ⁻¹ ^ r * K.f r (fun i => u i / ψ)⟩

def single (d : ℕ) (F : (Fin d → ℝ) → ℝ) : Kern :=
  ⟨fun r u => if h : r = d then F (fun i => u (Fin.cast h.symm i)) else 0⟩

end Kern

structure FnRegular {r : ℕ} (F : (Fin r → ℝ) → ℝ) : Prop where
  meas : Measurable F
  bdd : ∃ C : ℝ, ∀ u, |F u| ≤ C
  supp : ∃ R : ℝ, ∀ u, F u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R
  ae_cont : ∀ᵐ u ∂(volume : Measure (Fin r → ℝ)), ContinuousAt F u

def FnSymm {r : ℕ} (F : (Fin r → ℝ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin r)) (u : Fin r → ℝ), F (u ∘ σ) = F u

namespace Kern

structure Regular (K : Kern) : Prop where
  deg : ∃ R : ℕ, ∀ r, R < r → ∀ u, K.f r u = 0
  reg : ∀ r, FnRegular (K.f r)
  symm : ∀ r, FnSymm (K.f r)

def LenLE (K : Kern) (h : ℝ) : Prop := ∀ r u, K.f r u ≠ 0 → ∑ i, u i ≤ h

end Kern

namespace FnRegular

variable {r : ℕ}

theorem add {F G : (Fin r → ℝ) → ℝ} (hF : FnRegular F) (hG : FnRegular G) : FnRegular (fun u => F u + G u) where
  meas := hF.meas.add hG.meas
  bdd := by
    obtain ⟨C, hC⟩ := hF.bdd
    obtain ⟨D, hD⟩ := hG.bdd
    exact ⟨C + D, fun u => (abs_add_le _ _).trans (add_le_add (hC u) (hD u))⟩
  supp := by
    obtain ⟨R, hR⟩ := hF.supp
    obtain ⟨R', hR'⟩ := hG.supp
    refine ⟨max R R', fun u hu i => ?_⟩
    by_cases h : F u = 0
    · have : G u ≠ 0 := by simpa [h] using hu
      exact ⟨(hR' u this i).1, (hR' u this i).2.trans (le_max_right _ _)⟩
    · exact ⟨(hR u h i).1, (hR u h i).2.trans (le_max_left _ _)⟩
  ae_cont := (hF.ae_cont.and hG.ae_cont).mono fun _ h => h.1.add h.2

theorem const_mul {F : (Fin r → ℝ) → ℝ} (c : ℝ) (hF : FnRegular F) : FnRegular (fun u => c * F u) where
  meas := hF.meas.const_mul c
  bdd := by
    obtain ⟨C, hC⟩ := hF.bdd
    exact ⟨|c| * C, fun u => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg c)⟩
  supp := by
    obtain ⟨R, hR⟩ := hF.supp
    exact ⟨R, fun u hu => hR u (right_ne_zero_of_mul hu)⟩
  ae_cont := hF.ae_cont.mono fun _ h => h.const_mul c

theorem zero : FnRegular (fun _ : Fin r → ℝ => (0 : ℝ)) where
  meas := measurable_const
  bdd := ⟨0, fun _ => by simp⟩
  supp := ⟨0, fun _ h => absurd rfl h⟩
  ae_cont := Filter.Eventually.of_forall fun _ => continuousAt_const

theorem const_zero (c : ℝ) : FnRegular (fun _ : Fin 0 → ℝ => c) where
  meas := measurable_const
  bdd := ⟨|c|, fun _ => le_rfl⟩
  supp := ⟨0, fun _ _ i => i.elim0⟩
  ae_cont := Filter.Eventually.of_forall fun _ => continuousAt_const

end FnRegular

theorem FnSymm.add {r : ℕ} {F G : (Fin r → ℝ) → ℝ} (hF : FnSymm F) (hG : FnSymm G) :
    FnSymm (fun u => F u + G u) := fun σ u => by simp only [hF σ u, hG σ u]

theorem FnSymm.const_mul {r : ℕ} {F : (Fin r → ℝ) → ℝ} (c : ℝ) (hF : FnSymm F) :
    FnSymm (fun u => c * F u) := fun σ u => by simp only [hF σ u]

namespace Kern

theorem Regular.add {K L : Kern} (hK : K.Regular) (hL : L.Regular) : (K + L).Regular where
  deg := by
    obtain ⟨R, hR⟩ := hK.deg
    obtain ⟨R', hR'⟩ := hL.deg
    exact ⟨max R R', fun r hr u => by
      simp [hR r (lt_of_le_of_lt (le_max_left _ _) hr) u, hR' r (lt_of_le_of_lt (le_max_right _ _) hr) u]⟩
  reg r := (hK.reg r).add (hL.reg r)
  symm r := (hK.symm r).add (hL.symm r)

theorem Regular.smul {K : Kern} (c : ℝ) (hK : K.Regular) : (c • K).Regular where
  deg := by
    obtain ⟨R, hR⟩ := hK.deg
    exact ⟨R, fun r hr u => by simp [hR r hr u]⟩
  reg r := (hK.reg r).const_mul c
  symm r := (hK.symm r).const_mul c

theorem regular_zero : (0 : Kern).Regular where
  deg := ⟨0, fun _ _ _ => rfl⟩
  reg _ := FnRegular.zero
  symm _ := fun _ _ => rfl

theorem regular_one : (1 : Kern).Regular where
  deg := ⟨0, fun r hr u => by rw [one_f, if_neg (by omega)]⟩
  reg r := by
    by_cases h : r = 0
    · subst h
      exact FnRegular.const_zero 1
    · have : (1 : Kern).f r = fun _ => 0 := funext fun u => by rw [one_f, if_neg h]
      rw [this]
      exact FnRegular.zero
  symm _ := fun _ _ => rfl

theorem Regular.sum {ι : Type*} (s : Finset ι) (K : ι → Kern) (hK : ∀ i ∈ s, (K i).Regular) :
    (∑ i ∈ s, K i).Regular := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regular_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hK a (Finset.mem_insert_self a s)).add (ih fun i hi => hK i (Finset.mem_insert_of_mem hi))

def restrictLin {r : ℕ} (S : Finset (Fin r)) : (Fin r → ℝ) →ₗ[ℝ] (Fin S.card → ℝ) :=
  LinearMap.funLeft ℝ ℝ (S.orderEmbOfFin rfl)

theorem restrict_continuous {r : ℕ} (S : Finset (Fin r)) : Continuous fun u : Fin r → ℝ => restrict u S :=
  continuous_pi fun _ => continuous_apply _

theorem restrict_measurable {r : ℕ} (S : Finset (Fin r)) : Measurable fun u : Fin r → ℝ => restrict u S :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem ae_restrict_of_ae {r : ℕ} (S : Finset (Fin r)) {p : (Fin S.card → ℝ) → Prop}
    (hp : ∀ᵐ v ∂(volume : Measure (Fin S.card → ℝ)), p v) :
    ∀ᵐ u ∂(volume : Measure (Fin r → ℝ)), p (restrict u S) := by
  have hsurj : Function.Surjective (restrictLin S) :=
    LinearMap.funLeft_surjective_of_injective _ _ _ (S.orderEmbOfFin rfl).injective
  obtain ⟨c, -, hc⟩ := (restrictLin S).exists_map_addHaar_eq_smul_addHaar
    (volume : Measure (Fin r → ℝ)) (volume : Measure (Fin S.card → ℝ)) hsurj
  have hq : QuasiMeasurePreserving (restrictLin S) (volume : Measure (Fin r → ℝ))
      (volume : Measure (Fin S.card → ℝ)) :=
    ⟨(restrictLin S).continuous_of_finiteDimensional.measurable, by
      rw [hc]; exact Measure.smul_absolutelyContinuous⟩
  exact hq.ae hp

theorem f_restrict_eq_of_injective (K : Kern) {r n : ℕ} (hs : FnSymm (K.f n)) (u : Fin r → ℝ)
    (T : Finset (Fin r)) (g : Fin n → Fin r) (hg : Function.Injective g) (hmem : ∀ x, g x ∈ T)
    (hcard : T.card = n) : K.f T.card (restrict u T) = K.f n (u ∘ g) := by
  have hbij : Function.Bijective (fun i : Fin n => (⟨g i, hmem i⟩ : T)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => hg (congrArg Subtype.val h), ?_⟩
    simp [hcard]
  let τ : Equiv.Perm (Fin n) := (Equiv.ofBijective _ hbij).trans (T.orderIsoOfFin hcard).symm.toEquiv
  have hτ : ∀ i, T.orderEmbOfFin hcard (τ i) = g i := by
    intro i
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [τ]
  rw [K.f_restrict_eq u T (T.orderEmbOfFin hcard) (T.orderEmbOfFin hcard).strictMono
    (fun x => Finset.orderEmbOfFin_mem _ _ _) hcard, ← hs τ (u ∘ T.orderEmbOfFin hcard)]
  congr 1
  funext i
  simp [hτ]

theorem Regular.mul {K L : Kern} (hK : K.Regular) (hL : L.Regular) : (K * L).Regular where
  deg := by
    obtain ⟨RK, hRK⟩ := hK.deg
    obtain ⟨RL, hRL⟩ := hL.deg
    refine ⟨RK + RL, fun r hr u => ?_⟩
    rw [mul_f]
    refine Finset.sum_eq_zero fun S _ => ?_
    have h := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at h
    by_cases hS : RK < S.card
    · rw [hRK _ hS, zero_mul]
    · rw [hRL _ (by omega), mul_zero]
  reg r := by
    have hfun : (K * L).f r = fun u =>
        ∑ S : Finset (Fin r), K.f S.card (restrict u S) * L.f Sᶜ.card (restrict u Sᶜ) :=
      funext fun u => mul_f K L r u
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfun]
      exact Finset.measurable_sum _ fun S _ =>
        ((hK.reg _).meas.comp (restrict_measurable S)).mul ((hL.reg _).meas.comp (restrict_measurable Sᶜ))
    · choose CK hCK using fun k => (hK.reg k).bdd
      choose CL hCL using fun k => (hL.reg k).bdd
      refine ⟨∑ S : Finset (Fin r), CK S.card * CL Sᶜ.card, fun u => ?_⟩
      rw [mul_f]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hCK _ _) (hCL _ _) (abs_nonneg _) ((abs_nonneg _).trans (hCK _ (restrict u S)))
    · choose RK hRK using fun k => (hK.reg k).supp
      choose RL hRL using fun k => (hL.reg k).supp
      refine ⟨∑ k ∈ Finset.range (r + 1), (|RK k| + |RL k|), fun u hu i => ?_⟩
      rw [mul_f] at hu
      obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      have hK0 := left_ne_zero_of_mul hS
      have hL0 := right_ne_zero_of_mul hS
      have hle : ∀ k, k ≤ r → |RK k| + |RL k| ≤ ∑ k ∈ Finset.range (r + 1), (|RK k| + |RL k|) :=
        fun k hk => Finset.single_le_sum (f := fun k => |RK k| + |RL k|) (fun k _ => by positivity)
          (Finset.mem_range.mpr (by omega))
      have hcS : S.card ≤ r := by simpa using Finset.card_le_univ S
      have hcS' : Sᶜ.card ≤ r := by simpa using Finset.card_le_univ Sᶜ
      by_cases hi : i ∈ S
      · have hj : S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i := by
          rw [← Finset.coe_orderIsoOfFin_apply]; simp
        have h1 := hRK _ _ hK0 ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)
        simp only [restrict, hj] at h1
        exact ⟨h1.1, h1.2.trans ((le_abs_self _).trans
          ((le_add_of_nonneg_right (abs_nonneg _)).trans (hle _ hcS)))⟩
      · have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        have hj : Sᶜ.orderEmbOfFin rfl ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, hi'⟩) = i := by
          rw [← Finset.coe_orderIsoOfFin_apply]; simp
        have h1 := hRL _ _ hL0 ((Sᶜ.orderIsoOfFin rfl).symm ⟨i, hi'⟩)
        simp only [restrict, hj] at h1
        exact ⟨h1.1, h1.2.trans ((le_abs_self _).trans
          ((le_add_of_nonneg_left (abs_nonneg _)).trans (hle _ hcS')))⟩
    · have hterm : ∀ S : Finset (Fin r), ∀ᵐ u ∂(volume : Measure (Fin r → ℝ)),
          ContinuousAt (fun u => K.f S.card (restrict u S) * L.f Sᶜ.card (restrict u Sᶜ)) u := by
        intro S
        filter_upwards [ae_restrict_of_ae S (hK.reg S.card).ae_cont,
          ae_restrict_of_ae Sᶜ (hL.reg Sᶜ.card).ae_cont] with u h1 h2
        exact (h1.comp (restrict_continuous S).continuousAt).mul
          (h2.comp (restrict_continuous Sᶜ).continuousAt)
      filter_upwards [Filter.eventually_all.mpr hterm] with u hu
      rw [hfun]
      exact tendsto_finsetSum _ fun S _ => hu S
  symm r := by
    intro σ u
    rw [mul_f, mul_f]
    refine Fintype.sum_equiv (Equiv.finsetCongr σ) _ _ (fun S => ?_)
    rw [Equiv.finsetCongr_apply]
    have e1 : K.f (S.map σ.toEmbedding).card (restrict u (S.map σ.toEmbedding)) =
        K.f S.card (restrict (u ∘ σ) S) :=
      K.f_restrict_eq_of_injective (hK.symm _) u _ (fun j => σ (S.orderEmbOfFin rfl j))
        (σ.injective.comp (S.orderEmbOfFin rfl).injective)
        (fun j => Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem _ _ _)) (Finset.card_map _)
    have e2 : L.f (S.map σ.toEmbedding)ᶜ.card (restrict u (S.map σ.toEmbedding)ᶜ) =
        L.f Sᶜ.card (restrict (u ∘ σ) Sᶜ) := by
      refine L.f_restrict_eq_of_injective (hL.symm _) u _ (fun j => σ (Sᶜ.orderEmbOfFin rfl j))
        (σ.injective.comp (Sᶜ.orderEmbOfFin rfl).injective) (fun j => ?_) ?_
      · have hj := Finset.orderEmbOfFin_mem Sᶜ rfl j
        rw [Finset.mem_compl] at hj ⊢
        rw [Finset.mem_map_equiv]
        simpa using hj
      · rw [Finset.card_compl, Finset.card_compl, Finset.card_map]
    rw [e1, e2]

theorem regular_single (d : ℕ) {F : (Fin d → ℝ) → ℝ} (hF : FnRegular F) (hs : FnSymm F) :
    (single d F).Regular where
  deg := ⟨d, fun r hr u => by
    simp only [single]
    rw [dif_neg (by omega)]⟩
  reg r := by
    by_cases h : r = d
    · subst h
      have : (single r F).f r = F := funext fun u => by simp [single]
      rw [this]
      exact hF
    · have : (single d F).f r = fun _ => 0 := funext fun u => by simp [single, h]
      rw [this]
      exact FnRegular.zero
  symm r := by
    by_cases h : r = d
    · subst h
      have : (single r F).f r = F := funext fun u => by simp [single]
      rw [this]
      exact hs
    · have : (single d F).f r = fun _ => 0 := funext fun u => by simp [single, h]
      rw [this]
      exact fun _ _ => rfl

theorem dilate_add (ψ : ℝ) (K L : Kern) : (K + L).dilate ψ = K.dilate ψ + L.dilate ψ := by
  ext r u
  simp [dilate, mul_add]

theorem dilate_smul (ψ c : ℝ) (K : Kern) : (c • K).dilate ψ = c • K.dilate ψ := by
  ext r u
  simp only [dilate, smul_f]
  ring

theorem dilate_zero (ψ : ℝ) : (0 : Kern).dilate ψ = 0 := by
  ext r u
  simp [dilate]

theorem dilate_mul (ψ : ℝ) (K L : Kern) : (K * L).dilate ψ = K.dilate ψ * L.dilate ψ := by
  ext r u
  simp only [dilate, mul_f, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at h
  have hp : ψ⁻¹ ^ r = ψ⁻¹ ^ S.card * ψ⁻¹ ^ Sᶜ.card := by rw [← pow_add, h]
  rw [hp]
  show ψ⁻¹ ^ S.card * ψ⁻¹ ^ Sᶜ.card *
      (K.f S.card (restrict (fun i => u i / ψ) S) * L.f Sᶜ.card (restrict (fun i => u i / ψ) Sᶜ)) =
    ψ⁻¹ ^ S.card * K.f S.card (restrict (fun i => u i / ψ) S) *
      (ψ⁻¹ ^ Sᶜ.card * L.f Sᶜ.card (restrict (fun i => u i / ψ) Sᶜ))
  ring

end Kern

theorem integrableOn_Ici_of_bdd {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : AEStronglyMeasurable G (volume.restrict (Set.Ici (0 : Fin n → ℝ)))) {C R : ℝ}
    (hbd : ∀ x, (∀ i, 0 ≤ x i ∧ x i ≤ R) → |G x| ≤ C) (hsupp : ∀ x, G x ≠ 0 → ∀ i, 0 ≤ x i ∧ x i ≤ R) :
    IntegrableOn G (Set.Ici (0 : Fin n → ℝ)) := by
  set B : Set (Fin n → ℝ) := Set.Icc 0 (fun _ => R)
  have hmem : ∀ x, x ∈ B ↔ ∀ i, 0 ≤ x i ∧ x i ≤ R := fun x => by
    simp only [B, Set.mem_Icc, Pi.le_def]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  have hgi : Integrable (B.indicator fun _ => C) :=
    (integrableOn_const (μ := volume) (s := B) (C := C) measure_Icc_lt_top.ne).integrable_indicator
      measurableSet_Icc
  refine Integrable.mono' hgi.restrict hG (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
    exact hbd x ((hmem x).mp hx)
  · have h0 : G x = 0 := by
      by_contra h
      exact hx ((hmem x).mpr (hsupp x h))
    rw [Set.indicator_of_notMem hx, h0, norm_zero]

theorem integrableOn_prod_mul {n : ℕ} {H : (Fin n → ℝ) → ℝ} (hH : Measurable H) {C R : ℝ}
    (hC : ∀ u, |H u| ≤ C) (hR : ∀ u, H u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R) :
    IntegrableOn (fun u => (∏ i, u i) * H u) (Set.Ici (0 : Fin n → ℝ)) := by
  refine integrableOn_Ici_of_bdd (C := |R| ^ n * C) (R := R)
    ((Finset.measurable_prod _ fun i _ => measurable_pi_apply i).mul hH).aestronglyMeasurable
    (fun x hx => ?_) (fun x hx => hR x (right_ne_zero_of_mul hx))
  rw [abs_mul, Finset.abs_prod]
  have h1 : ∏ i, |x i| ≤ |R| ^ n := by
    calc ∏ i, |x i| ≤ ∏ _i : Fin n, |R| :=
          Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
            rw [abs_of_nonneg (hx i).1]
            exact (hx i).2.trans (le_abs_self R)
      _ = |R| ^ n := by simp [Finset.prod_const]
  exact mul_le_mul h1 (hC x) (abs_nonneg _) (pow_nonneg (abs_nonneg R) n)

def pairT1 (A C : Kern) (r : ℕ) (u : Fin r → ℝ) : ℝ := (∏ i, u i) * (A.f r u * C.f r u)

def pairT2 (A C : Kern) (r : ℕ) (w : Fin (r + 1) → ℝ) : ℝ :=
  (∏ i, w i) * (A.f (r + 1) w * C.f r (Fin.init w) + A.f r (Fin.init w) * C.f (r + 1) w)

def pairTerm (A C : Kern) (r : ℕ) : ℝ :=
  (r.factorial : ℝ)⁻¹ *
    ((∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 A C r u) - ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 A C r w)

def pairing (A C : Kern) : ℝ := ∑' r : ℕ, pairTerm A C r

theorem pairing_comm (A C : Kern) : pairing A C = pairing C A := by
  unfold pairing pairTerm pairT1 pairT2
  congr 1
  ext r
  congr 2
  · congr 1
    ext u
    ring
  · congr 1
    ext w
    ring

theorem pairTerm_eq_zero_of_deg {A : Kern} (C : Kern) {R : ℕ} (hR : ∀ r, R < r → ∀ u, A.f r u = 0) {r : ℕ}
    (hr : R < r) : pairTerm A C r = 0 := by
  have h1 : ∀ u, pairT1 A C r u = 0 := fun u => by simp [pairT1, hR r hr u]
  have h2 : ∀ w, pairT2 A C r w = 0 := fun w => by
    simp [pairT2, hR r hr, hR (r + 1) (by omega) w]
  simp [pairTerm, h1, h2]

theorem summable_pairTerm {A : Kern} (hA : A.Regular) (C : Kern) : Summable (pairTerm A C) := by
  obtain ⟨R, hR⟩ := hA.deg
  refine summable_of_ne_finset_zero (s := Finset.range (R + 1)) fun r hr => ?_
  exact pairTerm_eq_zero_of_deg C hR (by simp at hr; omega)

theorem integrableOn_pairT1 {A C : Kern} (hA : A.Regular) (hC : C.Regular) (r : ℕ) :
    IntegrableOn (pairT1 A C r) (Set.Ici 0) := by
  obtain ⟨CA, hCA⟩ := (hA.reg r).bdd
  obtain ⟨CC, hCC⟩ := (hC.reg r).bdd
  obtain ⟨R, hR⟩ := (hA.reg r).supp
  exact integrableOn_prod_mul ((hA.reg r).meas.mul (hC.reg r).meas) (C := CA * CC)
    (fun u => by
      rw [abs_mul]
      exact mul_le_mul (hCA u) (hCC u) (abs_nonneg _) ((abs_nonneg _).trans (hCA u)))
    (fun u hu => hR u (left_ne_zero_of_mul hu))

theorem measurable_init (r : ℕ) : Measurable (fun w : Fin (r + 1) → ℝ => Fin.init w) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem integrableOn_pairT2 {A C : Kern} (hA : A.Regular) (hC : C.Regular) (r : ℕ) :
    IntegrableOn (pairT2 A C r) (Set.Ici 0) := by
  obtain ⟨CA1, hCA1⟩ := (hA.reg (r + 1)).bdd
  obtain ⟨CA0, hCA0⟩ := (hA.reg r).bdd
  obtain ⟨CC1, hCC1⟩ := (hC.reg (r + 1)).bdd
  obtain ⟨CC0, hCC0⟩ := (hC.reg r).bdd
  obtain ⟨RA, hRA⟩ := (hA.reg (r + 1)).supp
  obtain ⟨RC, hRC⟩ := (hC.reg (r + 1)).supp
  have hmA0 := (hA.reg r).meas.comp (measurable_init r)
  have hmC0 := (hC.reg r).meas.comp (measurable_init r)
  refine integrableOn_prod_mul (C := CA1 * CC0 + CA0 * CC1) (R := max RA RC)
    (((hA.reg (r + 1)).meas.mul hmC0).add (hmA0.mul (hC.reg (r + 1)).meas)) (fun w => ?_) (fun w hw => ?_)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_mul (hCA1 w) (hCC0 (Fin.init w)) (abs_nonneg _) ((abs_nonneg _).trans (hCA1 w))
    · exact mul_le_mul (hCA0 (Fin.init w)) (hCC1 w) (abs_nonneg _)
        ((abs_nonneg _).trans (hCA0 (Fin.init w)))
  · intro i
    by_cases h : A.f (r + 1) w = 0
    · have h2 : C.f (r + 1) w ≠ 0 := by
        intro h2
        apply hw
        simp [h, h2]
      exact ⟨(hRC w h2 i).1, (hRC w h2 i).2.trans (le_max_right _ _)⟩
    · exact ⟨(hRA w h i).1, (hRA w h i).2.trans (le_max_left _ _)⟩

theorem pairing_add_left {A A' C : Kern} (hA : A.Regular) (hA' : A'.Regular) (hC : C.Regular) :
    pairing (A + A') C = pairing A C + pairing A' C := by
  unfold pairing
  rw [← (summable_pairTerm hA C).tsum_add (summable_pairTerm hA' C)]
  congr 1
  ext r
  have h1 : ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 (A + A') C r u =
      (∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 A C r u) + ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 A' C r u := by
    rw [← integral_add (integrableOn_pairT1 hA hC r) (integrableOn_pairT1 hA' hC r)]
    congr 1
    ext u
    simp only [pairT1, Kern.add_f]
    ring
  have h2 : ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 (A + A') C r w =
      (∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 A C r w) +
        ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 A' C r w := by
    rw [← integral_add (integrableOn_pairT2 hA hC r) (integrableOn_pairT2 hA' hC r)]
    congr 1
    ext w
    simp only [pairT2, Kern.add_f]
    ring
  simp only [pairTerm, h1, h2]
  ring

theorem pairing_smul_left (c : ℝ) (A C : Kern) : pairing (c • A) C = c * pairing A C := by
  unfold pairing
  rw [← tsum_mul_left]
  congr 1
  ext r
  have h1 : ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 (c • A) C r u =
      c * ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 A C r u := by
    rw [← integral_const_mul]
    congr 1
    ext u
    simp only [pairT1, Kern.smul_f]
    ring
  have h2 : ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 (c • A) C r w =
      c * ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 A C r w := by
    rw [← integral_const_mul]
    congr 1
    ext w
    simp only [pairT2, Kern.smul_f]
    ring
  simp only [pairTerm, h1, h2]
  ring

theorem pairing_zero_left (C : Kern) : pairing 0 C = 0 := by
  have := pairing_smul_left 0 0 C
  rwa [zero_smul, zero_mul] at this

theorem pairing_smul_right (c : ℝ) (A C : Kern) : pairing A (c • C) = c * pairing A C := by
  rw [pairing_comm, pairing_smul_left, pairing_comm]

theorem pairing_sum_left {ι : Type*} (s : Finset ι) (A : ι → Kern) {C : Kern} (hA : ∀ i ∈ s, (A i).Regular)
    (hC : C.Regular) : pairing (∑ i ∈ s, A i) C = ∑ i ∈ s, pairing (A i) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pairing_zero_left C
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, (A i).Regular := fun i hi => hA i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      pairing_add_left (hA a (Finset.mem_insert_self a s)) (Kern.Regular.sum s A hs) hC, ih hs]

theorem pairing_sum_right {ι : Type*} (s : Finset ι) {A : Kern} (C : ι → Kern) (hA : A.Regular)
    (hC : ∀ i ∈ s, (C i).Regular) : pairing A (∑ i ∈ s, C i) = ∑ i ∈ s, pairing A (C i) := by
  rw [pairing_comm, pairing_sum_left s C hC hA]
  exact Finset.sum_congr rfl fun i _ => pairing_comm _ _

end Distinct67
end
end Src_Distinct67_Kernel

section Src_Distinct67_Letter

open MeasureTheory Filter
open scoped BigOperators

noncomputable section

namespace Distinct67

inductive Letter

  | J (σ : ℝ → ℝ) (len : ℝ)

  | A (d : ℕ) (K : (Fin d → ℝ) → ℝ) (len : ℝ)

open Classical in

def primeTuples (d : ℕ) (X : ℝ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime).filter
    (fun p => StrictMono p ∧ ((∏ i, p i : ℕ) : ℝ) ≤ X)

namespace Letter

def len : Letter → ℝ
  | J _ h => h
  | A _ _ h => h

def kern : Letter → Kern
  | J σ _ => Kern.single 1 (fun u => σ (u 0))
  | A d K _ => Kern.single d K

def Regular : Letter → Prop
  | J σ h => 0 < h ∧ h ≤ 1 ∧ FnRegular (fun u : Fin 1 → ℝ => σ (u 0)) ∧ ∀ x, σ x ≠ 0 → 0 ≤ x ∧ x ≤ h
  | A d K h => 1 ≤ d ∧ 0 < h ∧ h ≤ 1 ∧ FnRegular K ∧ FnSymm K ∧
      ∀ u, K u ≠ 0 → (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ h

def eval (ψ T : ℝ) (s : ℂ) : Letter → ℂ
  | J σ h => ∑ n ∈ Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊,
      ((ArithmeticFunction.vonMangoldt n * (ψ⁻¹ * σ (un T n / ψ)) / Real.log T : ℝ) : ℂ) * (n : ℂ) ^ (-s)
  | A d K h => ∑ p ∈ primeTuples d (T ^ (ψ * h)),
      (((∏ i, un T (p i)) * (ψ⁻¹ ^ d * K (fun i => un T (p i) / ψ)) : ℝ) : ℂ) *
        ((∏ i, p i : ℕ) : ℂ) ^ (-s)

end Letter

abbrev Word := Multiset Letter

namespace Word

def eval (ψ T : ℝ) (s : ℂ) (W : Word) : ℂ := (W.map (Letter.eval ψ T s)).prod

def kern (W : Word) : Kern := (W.map Letter.kern).prod

def len (W : Word) : ℝ := (W.map Letter.len).sum

def Regular (W : Word) : Prop := ∀ L ∈ W, Letter.Regular L

end Word

section LPoly

variable {nL : ℕ} (L : Fin nL → Letter)

def lpEval (ψ T : ℝ) (s : ℂ) (p : MvPolynomial (Fin nL) ℝ) : ℂ :=
  MvPolynomial.aeval (fun i => (L i).eval ψ T s) p

def lpKern (p : MvPolynomial (Fin nL) ℝ) : Kern :=
  MvPolynomial.aeval (fun i => (L i).kern) p

def monoLen (m : Fin nL →₀ ℕ) : ℝ := ∑ i, (m i : ℝ) * (L i).len

def monoWord (m : Fin nL →₀ ℕ) : Word := m.toMultiset.map L

def lpLenLE (p : MvPolynomial (Fin nL) ℝ) (h : ℝ) : Prop := ∀ m ∈ p.support, monoLen L m ≤ h

structure Loc (nL : ℕ) where
  conj : Bool
  p : MvPolynomial (Fin nL) ℝ

def Loc.eval (x : Loc nL) (ψ T : ℝ) (s : ℂ) : ℂ :=
  if x.conj then star (lpEval L ψ T s x.p) else lpEval L ψ T s x.p

end LPoly

theorem Letter.kern_regular {L : Letter} (hL : L.Regular) : L.kern.Regular := by
  cases L with
  | J σ h =>
    obtain ⟨-, -, hreg, -⟩ := hL
    refine Kern.regular_single 1 hreg fun τ u => ?_
    have : τ = 1 := Subsingleton.elim _ _
    simp [this]
  | A d K h =>
    obtain ⟨-, -, -, hreg, hsymm, -⟩ := hL
    exact Kern.regular_single d hreg hsymm

theorem Word.kern_regular {W : Word} (hW : W.Regular) : W.kern.Regular := by
  induction W using Multiset.induction_on with
  | empty => simpa [Word.kern] using Kern.regular_one
  | cons a s ih =>
    have ha : a.Regular := hW a (Multiset.mem_cons_self a s)
    have hs : Word.Regular s := fun L hL => hW L (Multiset.mem_cons_of_mem hL)
    simpa [Word.kern] using (Letter.kern_regular ha).mul (ih hs)

theorem lpKern_regular {nL : ℕ} (L : Fin nL → Letter) (hL : ∀ i, (L i).Regular) (p : MvPolynomial (Fin nL) ℝ) :
    (lpKern L p).Regular := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [lpKern, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact Kern.regular_one.smul a
  | add p q hp hq =>
    simp only [lpKern, map_add] at hp hq ⊢
    exact hp.add hq
  | mul_X p i hp =>
    simp only [lpKern, map_mul, MvPolynomial.aeval_X] at hp ⊢
    exact hp.mul (Letter.kern_regular (hL i))

end Distinct67
end
end Src_Distinct67_Letter

section Src_Distinct67_Detector

open MeasureTheory Filter
open scoped BigOperators

noncomputable section

namespace Distinct67

def Ptilde (P : Polynomial ℝ) (θ u : ℝ) : ℝ := if 0 ≤ u ∧ u ≤ θ then P.eval (1 - u / θ) else 0

def mP (P : Polynomial ℝ) (θ : ℝ) : ℝ := P.eval 1 / 2 + θ * ∫ x in (0 : ℝ)..1, P.eval x

def Dgram (P R : Polynomial ℝ) (θ : ℝ) : ℝ :=
  mP P θ * mP R θ +
    (P.eval 1 * R.eval 1 + θ⁻¹ * ∫ x in (0 : ℝ)..1, P.derivative.eval x * R.derivative.eval x) / 12

def Bmol (P : Polynomial ℝ) (θ T : ℝ) (s : ℂ) : ℂ :=
  ∑ k ∈ BHB.Krange θ T,
    (((ArithmeticFunction.moebius k : ℝ) *
      P.eval (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)) : ℝ) : ℂ) * (k : ℂ) ^ (-s)

def detector (P : Polynomial ℝ) (θ T : ℝ) (s : ℂ) : ℂ :=
  deriv riemannZeta s * Bmol P θ T s / (Real.log T : ℂ)

def Dd (P : Polynomial ℝ) (θ : ℝ) (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
    (Ptilde P θ (∑ i ∈ S, u i) *
        (1 / 2 - ∑ i ∈ Sᶜ, u i + (∑ i ∈ Sᶜ, u i) ^ 2 / 2 - ∑ i ∈ Sᶜ, u i ^ 2) +
      (1 - ∑ i ∈ Sᶜ, u i) * ∫ t in Set.Ioi (∑ i ∈ S, u i), Ptilde P θ t)

def Delta (P : Polynomial ℝ) (θ ψ : ℝ) (K : Kern) : ℝ :=
  ∑' r : ℕ, (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), (K.dilate ψ).f r u * Dd P θ r u

theorem poly_integral_mul_self_pos {R : Polynomial ℝ} (hR : R ≠ 0) :
    0 < ∫ x in (0 : ℝ)..1, R.eval x * R.eval x := by
  have hc : Continuous fun x => R.eval x * R.eval x := R.continuous.mul R.continuous
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => mul_self_nonneg (R.eval x)) (hc.intervalIntegrable 0 1)]
  refine ⟨zero_lt_one, ?_⟩
  have hfin : ({x | R.IsRoot x} : Set ℝ).Finite := Polynomial.finite_setOfPred_isRoot hR
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ (Function.support (fun x => R.eval x * R.eval x) ∩ Set.Ioc 0 1) ∪
      {x | R.IsRoot x} := by
    intro x hx
    by_cases h : R.IsRoot x
    · exact Or.inr h
    · exact Or.inl ⟨by simpa [Function.mem_support] using h, hx⟩
  have h1 := measure_mono (μ := volume) hsub
  have h2 := measure_union_le (μ := volume)
    (Function.support (fun x => R.eval x * R.eval x) ∩ Set.Ioc (0 : ℝ) 1) {x | R.IsRoot x}
  rw [hfin.measure_zero volume, add_zero] at h2
  have h3 : volume (Set.Ioc (0 : ℝ) 1) = 1 := by simp
  have := h1.trans h2
  rw [h3] at this
  exact lt_of_lt_of_le zero_lt_one this

theorem Dgram_posDef {K : ℕ} (P : Fin K → Polynomial ℝ) (hP0 : ∀ i, (P i).eval 0 = 0)
    (hP : LinearIndependent ℝ P) {θ : ℝ} (hθ : 0 < θ) :
    (Matrix.of fun i l => Dgram (P i) (P l) θ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x hx => ?_⟩
  · simp only [Matrix.of_apply, star_trivial, Dgram]
    rw [mul_comm (mP (P j) θ), mul_comm ((P j).eval 1)]
    congr 4
    exact intervalIntegral.integral_congr fun t _ => mul_comm _ _
  set Q : Polynomial ℝ := ∑ i, x i • P i with hQ
  have hQe : ∀ t, Q.eval t = ∑ i, x i * (P i).eval t := fun t => by
    simp [hQ, Polynomial.eval_finsetSum]
  have hQd : ∀ t, Q.derivative.eval t = ∑ i, x i * (P i).derivative.eval t := fun t => by
    simp [hQ, Polynomial.eval_finsetSum]
  have hmQ : mP Q θ = ∑ i, x i * mP (P i) θ := by
    simp only [mP, hQe]
    rw [intervalIntegral.integral_finsetSum fun i _ =>
      ((P i).continuous.const_mul (x i)).intervalIntegrable 0 1]
    simp only [intervalIntegral.integral_const_mul, Finset.sum_div, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hIQ : ∫ t in (0 : ℝ)..1, Q.derivative.eval t * Q.derivative.eval t =
      ∑ i, ∑ l, x i * x l * ∫ t in (0 : ℝ)..1, (P i).derivative.eval t * (P l).derivative.eval t := by
    simp only [hQd, Finset.sum_mul_sum]
    rw [intervalIntegral.integral_finsetSum fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum fun l _ => ?_]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext t; ring
      · exact (((P i).derivative.continuous.const_mul (x i)).mul
          ((P l).derivative.continuous.const_mul (x l))).intervalIntegrable 0 1
    · exact (continuous_finsetSum _ fun l _ => (((P i).derivative.continuous.const_mul (x i)).mul
          ((P l).derivative.continuous.const_mul (x l)))).intervalIntegrable 0 1
  have hquad : dotProduct (star x) (Matrix.mulVec (Matrix.of fun i l => Dgram (P i) (P l) θ) x) =
      mP Q θ ^ 2 + (Q.eval 1 ^ 2 +
        θ⁻¹ * ∫ t in (0 : ℝ)..1, Q.derivative.eval t * Q.derivative.eval t) / 12 := by
    rw [hIQ, hmQ, hQe]
    have e2 : (∑ i, x i * mP (P i) θ) ^ 2 + ((∑ i, x i * (P i).eval 1) ^ 2 + θ⁻¹ *
        ∑ i, ∑ l, x i * x l * ∫ t in (0 : ℝ)..1, (P i).derivative.eval t * (P l).derivative.eval t) / 12 =
        ∑ i, ∑ l, x i * x l * Dgram (P i) (P l) θ := by
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Dgram]
      ring
    rw [e2]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hquad]
  by_cases hQ0 : Q.derivative = 0
  · exfalso
    apply hx
    have hQc : Q = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hQ0),
        Polynomial.coeff_zero_eq_eval_zero, hQe]
      simp [hP0]
    funext i
    exact Fintype.linearIndependent_iff.mp hP x hQc i
  · have := poly_integral_mul_self_pos hQ0
    have hθi : 0 < θ⁻¹ := inv_pos.mpr hθ
    have : 0 < θ⁻¹ * ∫ t in (0 : ℝ)..1, Q.derivative.eval t * Q.derivative.eval t := mul_pos hθi this
    positivity

theorem Ptilde_measurable (P : Polynomial ℝ) (θ : ℝ) : Measurable (Ptilde P θ) := by
  unfold Ptilde
  exact Measurable.ite (measurableSet_Icc (a := (0 : ℝ)) (b := θ))
    ((Polynomial.continuous P).measurable.comp (measurable_const.sub (measurable_id.div_const θ)))
    measurable_const

theorem Ptilde_eqOn {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) :
    Set.EqOn (Ptilde P θ) (fun t => P.eval (1 - min t θ / θ)) (Set.Ici 0) := by
  intro t ht
  simp only [Ptilde]
  by_cases h : t ≤ θ
  · rw [if_pos ⟨ht, h⟩, min_eq_left h]
  · rw [if_neg (fun h' => h h'.2), min_eq_right (le_of_not_ge h), div_self hθ.ne', sub_self, hP0]

theorem Ptilde_continuousOn {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (Ptilde P θ) (Set.Ici 0) :=
  ((Polynomial.continuous P).comp (continuous_const.sub
    ((continuous_id.min continuous_const).div_const θ))).continuousOn.congr (Ptilde_eqOn hP0 hθ)

theorem Ptilde_integrable (P : Polynomial ℝ) {θ : ℝ} (hθ : 0 < θ) : Integrable (Ptilde P θ) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Polynomial.continuous P).continuousOn
  have hgi : Integrable ((Set.Icc (0 : ℝ) θ).indicator fun _ => M) :=
    (integrableOn_const (μ := volume) (s := Set.Icc (0 : ℝ) θ) (C := M) measure_Icc_lt_top.ne).integrable_indicator
      measurableSet_Icc
  refine Integrable.mono' hgi (Ptilde_measurable P θ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  by_cases h : 0 ≤ t ∧ t ≤ θ
  · rw [Set.indicator_of_mem (show t ∈ Set.Icc (0 : ℝ) θ from h)]
    simp only [Ptilde, if_pos h]
    refine hM _ ⟨?_, ?_⟩
    · rw [sub_nonneg, div_le_one hθ]; exact h.2
    · have : 0 ≤ t / θ := div_nonneg h.1 hθ.le
      linarith
  · rw [Set.indicator_of_notMem (show t ∉ Set.Icc (0 : ℝ) θ from h)]
    simp [Ptilde, if_neg h]

theorem Dd_continuousOn {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (d : ℕ) :
    ContinuousOn (Dd P θ d) (Set.Ici 0) := by
  have hPt := Ptilde_continuousOn hP0 hθ
  have hpr : ContinuousOn (fun x => ∫ t in Set.Ioi x, Ptilde P θ t) (Set.Ici (-1)) :=
    (Ptilde_integrable P hθ).integrableOn.continuousOn_Ici_primitive_Ioi
  unfold Dd
  refine continuousOn_finsetSum _ fun S _ => ?_
  have hs : Continuous fun u : Fin d → ℝ => ∑ i ∈ S, u i :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have hc : Continuous fun u : Fin d → ℝ => ∑ i ∈ Sᶜ, u i :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  have hc2 : Continuous fun u : Fin d → ℝ => ∑ i ∈ Sᶜ, u i ^ 2 :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  have hmaps : Set.MapsTo (fun u : Fin d → ℝ => ∑ i ∈ S, u i) (Set.Ici 0) (Set.Ici 0) := fun u hu =>
    Finset.sum_nonneg fun i _ => hu i
  have hmaps' : Set.MapsTo (fun u : Fin d → ℝ => ∑ i ∈ S, u i) (Set.Ici 0) (Set.Ici (-1)) := fun u hu =>
    le_trans (by norm_num) (Finset.sum_nonneg fun i _ => hu i : (0 : ℝ) ≤ ∑ i ∈ S, u i)
  refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
  · exact (hPt.comp hs.continuousOn hmaps).mul
      ((((continuous_const.sub hc).add ((hc.pow 2).div_const 2)).sub hc2).continuousOn)
  · exact (continuous_const.sub hc).continuousOn.mul (hpr.comp hs.continuousOn hmaps')

theorem integrableOn_dilate_mul_Dd {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {ψ : ℝ}
    (hψ : 0 < ψ) {K : Kern} (hK : K.Regular) (r : ℕ) :
    IntegrableOn (fun u => (K.dilate ψ).f r u * Dd P θ r u) (Set.Ici 0) := by
  obtain ⟨C, hC⟩ := (hK.reg r).bdd
  obtain ⟨R, hR⟩ := (hK.reg r).supp
  have hD := Dd_continuousOn hP0 hθ r
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Fin r → ℝ)) (b := fun _ => ψ * R)).exists_bound_of_continuousOn
    (hD.mono Set.Icc_subset_Ici_self)
  have hmeasK : Measurable fun u : Fin r → ℝ => (K.dilate ψ).f r u :=
    measurable_const.mul ((hK.reg r).meas.comp
      (Measurable.of_eval fun i => by fun_prop))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine integrableOn_Ici_of_bdd (C := |ψ⁻¹ ^ r| * C * M) (R := ψ * R)
    (hmeasK.aestronglyMeasurable.mul (hD.aestronglyMeasurable measurableSet_Ici)) ?_ ?_
  · intro x hx
    have hxB : x ∈ Set.Icc (0 : Fin r → ℝ) (fun _ => ψ * R) := ⟨fun i => (hx i).1, fun i => (hx i).2⟩
    have h1 := hM x hxB
    rw [Real.norm_eq_abs] at h1
    rw [abs_mul]
    simp only [Kern.dilate, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)) h1 (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) hC0)
  · intro x hx i
    have h1 : K.f r (fun i => x i / ψ) ≠ 0 := fun h => hx (by simp [Kern.dilate, h])
    obtain ⟨h2, h3⟩ := hR _ h1 i
    have e : x i = ψ * (x i / ψ) := by field_simp
    rw [e]
    exact ⟨mul_nonneg hψ.le h2, mul_le_mul_of_nonneg_left h3 hψ.le⟩

theorem summable_Delta_term (P : Polynomial ℝ) (θ ψ : ℝ) {K : Kern} (hK : K.Regular) :
    Summable fun r : ℕ => (r.factorial : ℝ)⁻¹ *
      ∫ u in Set.Ici (0 : Fin r → ℝ), (K.dilate ψ).f r u * Dd P θ r u := by
  obtain ⟨N, hN⟩ := hK.deg
  refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun r hr => ?_
  have : ∀ u, (K.dilate ψ).f r u = 0 := fun u => by
    simp [Kern.dilate, hN r (by simp at hr; omega)]
  simp [this]

theorem Delta_add {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {ψ : ℝ} (hψ : 0 < ψ)
    {K K' : Kern} (hK : K.Regular) (hK' : K'.Regular) :
    Delta P θ ψ (K + K') = Delta P θ ψ K + Delta P θ ψ K' := by
  unfold Delta
  rw [← (summable_Delta_term P θ ψ hK).tsum_add (summable_Delta_term P θ ψ hK')]
  congr 1
  ext r
  rw [Kern.dilate_add, ← mul_add, ← integral_add (integrableOn_dilate_mul_Dd hP0 hθ hψ hK r)
    (integrableOn_dilate_mul_Dd hP0 hθ hψ hK' r)]
  congr 2
  ext u
  simp only [Kern.add_f]
  ring

theorem Delta_smul (P : Polynomial ℝ) (θ ψ c : ℝ) (K : Kern) : Delta P θ ψ (c • K) = c * Delta P θ ψ K := by
  unfold Delta
  rw [← tsum_mul_left]
  congr 1
  ext r
  rw [Kern.dilate_smul]
  simp only [Kern.smul_f, mul_assoc]
  rw [integral_const_mul]
  ring

theorem Delta_zero (P : Polynomial ℝ) (θ ψ : ℝ) : Delta P θ ψ 0 = 0 := by
  have := Delta_smul P θ ψ 0 0
  rwa [zero_smul, zero_mul] at this

theorem Delta_sum {P : Polynomial ℝ} (hP0 : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {ψ : ℝ} (hψ : 0 < ψ)
    {ι : Type*} (s : Finset ι) (K : ι → Kern) (hK : ∀ i ∈ s, (K i).Regular) :
    Delta P θ ψ (∑ i ∈ s, K i) = ∑ i ∈ s, Delta P θ ψ (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Delta_zero P θ ψ
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, (K i).Regular := fun i hi => hK i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Delta_add hP0 hθ hψ (hK a (Finset.mem_insert_self a s)) (Kern.Regular.sum s K hs), ih hs]

end Distinct67
end
end Src_Distinct67_Detector

section Src_Distinct67_Window

open MeasureTheory Filter Complex
open scoped BigOperators Real

noncomputable section

namespace Distinct67

structure Window where
  g : ℝ → ℂ
  supp : ∀ z, g z ≠ 0 → |z| ≤ 1 / 2
  bv : BoundedVariationOn g Set.univ
  meas : Measurable g

namespace Window

def check (W : Window) (y : ℂ) : ℂ := ∫ z, W.g z * Complex.exp (2 * π * I * z * y)

def bvNorm (W : Window) : ℝ := max (∫ z, ‖W.g z‖) ((eVariationOn W.g Set.univ).toReal / (2 * π))

end Window

variable {ν : ℕ}

def phiW (W : Fin ν → Window) (ψ : ℝ) (j k : Fin ν) (u : ℝ) : ℂ :=
  (ψ⁻¹ : ℂ) * ∫ z, (W j).g z * star ((W k).g (z - u / ψ))

def Gmat (W : Fin ν → Window) (ψ : ℝ) : Matrix (Fin ν) (Fin ν) ℂ := Matrix.of fun j k => phiW W ψ j k 0

def cvec (W : Fin ν → Window) : Fin ν → ℂ := fun j => ∫ z, (W j).g z

def ccStar (W : Fin ν → Window) : Matrix (Fin ν) (Fin ν) ℂ := Matrix.vecMulVec (cvec W) (star (cvec W))

def Jwin (W : Fin ν → Window) (ψ T : ℝ) (j k : Fin ν) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊T ^ ψ⌋₊,
    ((ArithmeticFunction.vonMangoldt n / Real.log T : ℝ) : ℂ) * phiW W ψ j k (un T n) * (n : ℂ) ^ (-s)

def Mo (W : Fin ν → Window) (ψ T : ℝ) (s : ℂ) : Matrix (Fin ν) (Fin ν) ℂ :=
  Matrix.of fun j k => Gmat W ψ j k - Jwin W ψ T j k s - star (Jwin W ψ T k j s)

def Mterm (W : Fin ν → Window) (ψ T : ℝ) (ρ : ℂ) (j k : Fin ν) (z : Zeta23.zetaZeroConfig.carrier) : ℂ :=
  (Zeta23.zeroMult z : ℂ) *
    ((W j).check ((ψ * ((z : ℂ).im - ρ.im) * Real.log T / (2 * π) : ℝ) : ℂ) *
      star ((W k).check ((ψ * ((z : ℂ).im - ρ.im) * Real.log T / (2 * π) : ℝ) : ℂ)))

def Mfull (W : Fin ν → Window) (ψ T : ℝ) (ρ : ℂ) : Matrix (Fin ν) (Fin ν) ℂ :=
  Matrix.of fun j k => ∑' z : Zeta23.zetaZeroConfig.carrier, Mterm W ψ T ρ j k z

def lambdaGamma (T γ : ℝ) : ℝ := Real.log (γ / (2 * π)) / Real.log T

def Qwin (W : Fin ν → Window) (ψ T : ℝ) (j k : Fin ν) (s : ℂ) : ℂ :=
  Jwin W ψ T j k s - (1 / 2 : ℂ) * ∫ z, (W j).g z * star ((W k).g z)

def locForm (W : Fin ν → Window) (ψ T : ℝ) (μ : ℕ) {ι : Type*} [Fintype ι]
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (x : ι → ℂ) (s : ℂ) : ℝ :=
  ∑ p, ∑ q, H p q * ((Mo W ψ T s - (μ : ℂ) • ccStar W) p.1 q.1 * x p.2 * star (x q.2)).re

end Distinct67
end
end Src_Distinct67_Window

section Src_Distinct67_WPA_ConfigAux

open MeasureTheory Filter Topology
open scoped BigOperators

noncomputable section

namespace Distinct67

namespace WPA

theorem monotone_indicator_Ici (a : ℝ) : Monotone (Set.indicator (Set.Ici a) (1 : ℝ → ℝ)) := by
  intro x y hxy
  by_cases hx : x ∈ Set.Ici a
  · have hy : y ∈ Set.Ici a := le_trans (Set.mem_Ici.mp hx) hxy
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    simp
  · rw [Set.indicator_of_notMem hx]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) y

theorem bv_indicator_Ici (a : ℝ) : BoundedVariationOn (Set.indicator (Set.Ici a) (1 : ℝ → ℝ)) Set.univ := by
  refine ((monotone_indicator_Ici a).monotoneOn _).boundedVariationOn (C := 1) fun x _ => ?_
  by_cases hx : x ∈ Set.Ici a
  · rw [Set.indicator_of_mem hx]; simp
  · rw [Set.indicator_of_notMem hx]; simp

theorem bv_indicator_Iic (b : ℝ) :
    BoundedVariationOn (fun x : ℝ => Set.indicator (Set.Ici (-b)) (1 : ℝ → ℝ) (-x)) Set.univ := by
  have h := eVariationOn.comp_eq_of_antitoneOn (Set.indicator (Set.Ici (-b)) (1 : ℝ → ℝ)) (t := Set.univ)
    (fun x : ℝ => -x) (fun x _ y _ hxy => neg_le_neg hxy)
  unfold BoundedVariationOn
  rw [show (fun x : ℝ => Set.indicator (Set.Ici (-b)) (1 : ℝ → ℝ) (-x)) =
    Set.indicator (Set.Ici (-b)) (1 : ℝ → ℝ) ∘ fun x => -x from rfl, h]
  exact ne_top_of_le_ne_top (bv_indicator_Ici (-b)) (eVariationOn.mono _ (Set.subset_univ _))

theorem bv_indicator_Icc (a b : ℝ) :
    BoundedVariationOn (Set.indicator (Set.Icc a b) (1 : ℝ → ℂ)) Set.univ := by
  have hm := (bv_indicator_Ici a).mul (bv_indicator_Iic b)
  have hc := Complex.isometry_ofReal.lipschitz.comp_boundedVariationOn hm
  convert hc using 1
  funext x
  simp only [Function.comp, Pi.mul_apply]
  by_cases h1 : a ≤ x <;> by_cases h2 : x ≤ b
  · have hx : x ∈ Set.Icc a b := ⟨h1, h2⟩
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_Ici.mpr h1),
      Set.indicator_of_mem (Set.mem_Ici.mpr (neg_le_neg h2))]
    simp
  · have hx : x ∉ Set.Icc a b := fun h => h2 h.2
    rw [Set.indicator_of_notMem hx,
      Set.indicator_of_notMem (show -x ∉ Set.Ici (-b) from fun h => h2 (by simpa using h))]
    simp
  · have hx : x ∉ Set.Icc a b := fun h => h1 h.1
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ Set.Ici a from h1)]
    simp
  · have hx : x ∉ Set.Icc a b := fun h => h1 h.1
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ Set.Ici a from h1)]
    simp

theorem volume_level_null {d : ℕ} (ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (v : Fin d → ℝ) (hv : ℓ v ≠ 0) (c : ℝ) :
    volume {u : Fin d → ℝ | ℓ u = c} = 0 := by
  let s : AffineSubspace ℝ (Fin d → ℝ) := AffineSubspace.mk' ((c / ℓ v) • v) (LinearMap.ker ℓ)
  have hs : (s : Set (Fin d → ℝ)) = {u | ℓ u = c} := by
    ext u
    simp only [SetLike.mem_coe, s, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub,
      map_smul, smul_eq_mul, Set.mem_ofPred_eq]
    rw [div_mul_cancel₀ c hv, sub_eq_zero]
  have hne : s ≠ ⊤ := by
    intro htop
    have hmem : ((c / ℓ v + 1) • v) ∈ (s : Set (Fin d → ℝ)) := by rw [htop]; trivial
    rw [hs, Set.mem_ofPred_eq, map_smul, smul_eq_mul, add_mul, div_mul_cancel₀ c hv, one_mul] at hmem
    exact hv (by linarith)
  rw [← hs]
  exact Measure.addHaar_affineSubspace volume s hne

theorem volume_coord_null {d : ℕ} (i : Fin d) (c : ℝ) : volume {u : Fin d → ℝ | u i = c} = 0 := by
  have := volume_level_null (LinearMap.proj i) (Pi.single i 1) (by simp) c
  simpa using this

theorem volume_sum_null {d : ℕ} (hd : 1 ≤ d) (c : ℝ) : volume {u : Fin d → ℝ | ∑ i, u i = c} = 0 := by
  let i₀ : Fin d := ⟨0, hd⟩
  have := volume_level_null (∑ i, LinearMap.proj i) (Pi.single i₀ 1) (by simp) c
  simpa using this

theorem ae_continuousAt_of_null {d : ℕ} {F : (Fin d → ℝ) → ℝ} {N : Set (Fin d → ℝ)} (hN : volume N = 0)
    (h : ∀ u, u ∉ N → ContinuousAt F u) : ∀ᵐ u ∂(volume : Measure (Fin d → ℝ)), ContinuousAt F u := by
  rw [ae_iff]
  refine measure_mono_null (fun u hu => ?_) hN
  by_contra h'
  exact hu (h u h')

theorem fnRegular_interval {a b : ℝ} (ha : 0 ≤ a) {τ : ℝ → ℝ} (hτ : Continuous τ) :
    FnRegular (fun u : Fin 1 → ℝ => if a < u 0 ∧ u 0 ≤ b then τ (u 0) else 0) where
  meas := by
    refine Measurable.ite ?_ (hτ.measurable.comp (measurable_pi_apply 0)) measurable_const
    exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (measurableSet_le (measurable_pi_apply 0) measurable_const)
  bdd := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hτ.continuousOn
    refine ⟨max C 0, fun u => ?_⟩
    split_ifs with h
    · exact (by simpa [Real.norm_eq_abs] using hC (u 0) ⟨h.1.le, h.2⟩ : |τ (u 0)| ≤ C).trans (le_max_left _ _)
    · simp
  supp := ⟨max b 0, fun u hu i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    split_ifs at hu with h
    · exact ⟨by linarith [h.1], h.2.trans (le_max_left _ _)⟩
    · exact absurd rfl hu⟩
  ae_cont := by
    refine ae_continuousAt_of_null (N := {u | u 0 = a} ∪ {u | u 0 = b})
      (measure_union_null (volume_coord_null 0 a) (volume_coord_null 0 b)) fun u hu => ?_
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hu
    have hc0 : Continuous fun u : Fin 1 → ℝ => u 0 := continuous_apply 0
    by_cases h : a < u 0 ∧ u 0 ≤ b
    · have hb : u 0 < b := lt_of_le_of_ne h.2 hu.2
      have hev : ∀ᶠ w in 𝓝 u, a < w 0 ∧ w 0 ≤ b :=
        eventually_of_mem (((isOpen_lt continuous_const hc0).inter (isOpen_lt hc0 continuous_const)).mem_nhds
          ⟨h.1, hb⟩) fun w hw => ⟨hw.1, le_of_lt hw.2⟩
      exact ((hτ.comp hc0).continuousAt).congr (hev.mono fun w hw => by simp [hw])
    · have hev : ∀ᶠ w in 𝓝 u, ¬(a < w 0 ∧ w 0 ≤ b) := by
        rcases not_and_or.mp h with h1 | h1
        · have : u 0 < a := lt_of_le_of_ne (not_lt.mp h1) hu.1
          exact eventually_of_mem ((isOpen_lt hc0 continuous_const).mem_nhds this) fun w hw h2 => by
            have : w 0 < a := hw
            linarith [h2.1]
        · have : b < u 0 := not_le.mp h1
          exact eventually_of_mem ((isOpen_lt continuous_const hc0).mem_nhds this) fun w hw h2 => by
            have : b < w 0 := hw
            linarith [h2.2]
      exact (continuousAt_const (y := (0 : ℝ))).congr (hev.mono fun w hw => by simp [hw])

theorem fnRegular_of_continuous {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : Continuous F) {R : ℝ}
    (hs : ∀ u, F u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R) : FnRegular F where
  meas := hF.measurable
  bdd := by
    obtain ⟨C, hC⟩ := (isCompact_univ_pi (fun _ : Fin d => isCompact_Icc (a := (0 : ℝ)) (b := R))).exists_bound_of_continuousOn
      hF.continuousOn
    refine ⟨max C 0, fun u => ?_⟩
    by_cases h : F u = 0
    · rw [h, abs_zero]; exact le_max_right _ _
    · have hu : u ∈ Set.univ.pi fun _ => Set.Icc (0 : ℝ) R := fun i _ => ⟨(hs u h i).1, (hs u h i).2⟩
      exact (by simpa [Real.norm_eq_abs] using hC u hu : |F u| ≤ C).trans (le_max_left _ _)
  supp := ⟨R, hs⟩
  ae_cont := Eventually.of_forall fun u => hF.continuousAt

theorem fnRegular_simplex {d : ℕ} (hd : 1 ≤ d) {K : (Fin d → ℝ) → ℝ} (hK : Continuous K) (c : ℝ) :
    FnRegular (fun u : Fin d → ℝ => if (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ c then K u else 0) where
  meas := by
    refine Measurable.ite ?_ hK.measurable measurable_const
    refine MeasurableSet.inter ?_ (measurableSet_le
      (continuous_finsetSum _ fun i _ => continuous_apply i).measurable measurable_const)
    have h := MeasurableSet.iInter fun i : Fin d =>
      measurableSet_le (measurable_const (a := (0 : ℝ))) (measurable_pi_apply (X := fun _ : Fin d => ℝ) i)
    have e : (⋂ i, {u : Fin d → ℝ | 0 ≤ u i}) = {u | ∀ i, 0 ≤ u i} := by ext u; simp
    rw [e] at h
    exact h
  bdd := by
    obtain ⟨C, hC⟩ := (isCompact_univ_pi (fun _ : Fin d => isCompact_Icc (a := (0 : ℝ)) (b := max c 0))).exists_bound_of_continuousOn
      hK.continuousOn
    refine ⟨max C 0, fun u => ?_⟩
    split_ifs with h
    · have hu : u ∈ Set.univ.pi fun _ => Set.Icc (0 : ℝ) (max c 0) := fun i _ =>
        ⟨h.1 i, ((Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans h.2).trans
          (le_max_left _ _)⟩
      exact (by simpa [Real.norm_eq_abs] using hC u hu : |K u| ≤ C).trans (le_max_left _ _)
    · simp
  supp := ⟨max c 0, fun u hu i => by
    split_ifs at hu with h
    · exact ⟨h.1 i, ((Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)).trans h.2).trans
        (le_max_left _ _)⟩
    · exact absurd rfl hu⟩
  ae_cont := by
    refine ae_continuousAt_of_null (N := (⋃ i, {u | u i = 0}) ∪ {u | ∑ i, u i = c})
      (measure_union_null (measure_iUnion_null fun i => volume_coord_null i 0) (volume_sum_null hd c))
      fun u hu => ?_
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hu
    have hsum : Continuous fun u : Fin d → ℝ => ∑ i, u i := continuous_finsetSum _ fun i _ => continuous_apply i
    by_cases h : (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ c
    · have hpos : ∀ i, 0 < u i := fun i => lt_of_le_of_ne (h.1 i) (Ne.symm (hu.1 i))
      have hlt : ∑ i, u i < c := lt_of_le_of_ne h.2 hu.2
      have hev : ∀ᶠ w in 𝓝 u, (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ c := by
        have h1 : ∀ᶠ w in 𝓝 u, ∀ i, 0 < w i :=
          eventually_all.mpr fun i => eventually_of_mem
            ((isOpen_lt continuous_const (continuous_apply i)).mem_nhds (hpos i)) fun w hw => hw
        have h2 : ∀ᶠ w in 𝓝 u, ∑ i, w i < c :=
          eventually_of_mem ((isOpen_lt hsum continuous_const).mem_nhds hlt) fun w hw => hw
        exact (h1.and h2).mono fun w hw => ⟨fun i => (hw.1 i).le, hw.2.le⟩
      exact hK.continuousAt.congr (hev.mono fun w hw => by simp [hw])
    · have hev : ∀ᶠ w in 𝓝 u, ¬((∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ c) := by
        rcases not_and_or.mp h with h1 | h1
        · push Not at h1
          obtain ⟨i, hi⟩ := h1
          exact eventually_of_mem ((isOpen_lt (continuous_apply i) continuous_const).mem_nhds hi)
            fun w hw h2 => by
              have : w i < 0 := hw
              linarith [h2.1 i]
        · have : c < ∑ i, u i := not_le.mp h1
          exact eventually_of_mem ((isOpen_lt continuous_const hsum).mem_nhds this) fun w hw h2 => by
            have : c < ∑ i, w i := hw
            linarith [h2.2]
      exact (continuousAt_const (y := (0 : ℝ))).congr (hev.mono fun w hw => by simp [hw])

theorem fnSymm_simplex {d : ℕ} {K : (Fin d → ℝ) → ℝ} (hK : FnSymm K) (c : ℝ) :
    FnSymm (fun u : Fin d → ℝ => if (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ c then K u else 0) := by
  intro σ u
  have h1 : (∀ i, 0 ≤ (u ∘ σ) i) ↔ ∀ i, 0 ≤ u i :=
    ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
  have h2 : ∑ i, (u ∘ σ) i = ∑ i, u i := Equiv.sum_comp σ u
  simp only [h1, h2, hK σ u]

end WPA

end Distinct67
end
end Src_Distinct67_WPA_ConfigAux

section Src_Distinct67_Config

open MeasureTheory Filter Complex
open scoped BigOperators Real

noncomputable section

namespace Distinct67

def stepG (w : ℝ) : ℝ → ℂ := Set.indicator (Set.Icc (-1 / 2) (-1 / 2 + w)) 1

theorem stepG_bv (w : ℝ) : BoundedVariationOn (stepG w) Set.univ :=
  WPA.bv_indicator_Icc _ _

theorem stepG_supp {w : ℝ} (hw : w ≤ 1) (z : ℝ) (hz : stepG w z ≠ 0) : |z| ≤ 1 / 2 := by
  unfold stepG at hz
  rw [Set.indicator_apply_ne_zero] at hz
  obtain ⟨⟨h1, h2⟩, -⟩ := hz
  rw [abs_le]
  constructor <;> linarith

theorem stepG_meas (w : ℝ) : Measurable (stepG w) :=
  measurable_const.indicator measurableSet_Icc

def stepWindow (w : ℝ) (hw : w ≤ 1) : Window :=
  ⟨stepG w, stepG_supp hw, stepG_bv w, stepG_meas w⟩

def hat (n m : ℕ) (u : ℝ) : ℝ :=
  if m = 0 then (if 0 < u ∧ u ≤ 1 / (n : ℝ) then 1 - n * u else 0)
  else max 0 (1 - |(n : ℝ) * u - m|)

def hatLetter (n m : ℕ) : Letter := Letter.J (hat n m) ((m + 1 : ℝ) / n)

def onHalf (σ : ℝ → ℝ) (u : ℝ) : ℝ := if 0 < u ∧ u ≤ 1 / 2 then σ u else 0

def letterY : Letter := Letter.J (onHalf fun _ => 1) (1 / 2)
def letterX : Letter := Letter.J (onHalf fun u => u) (1 / 2)
def letterP : Letter := Letter.J (onHalf fun u => 1 + 2 * u / 3 - 4 * u ^ 2 / 3) (1 / 2)
def letterK : Letter := Letter.J (onHalf fun u => u ^ 3) (1 / 2)

def onSimplex {d : ℕ} (K : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : ℝ :=
  if (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1 / 2 then K u else 0

def letterS : Letter := Letter.A 2 (onSimplex fun _ => 1) (1 / 2)
def letterV : Letter := Letter.A 2 (onSimplex fun u => (u 0 + u 1) / 2) (1 / 2)
def letterT : Letter := Letter.A 3 (onSimplex fun _ => 1) (1 / 2)
def letterA : Letter := Letter.A 3 (onSimplex fun u => (u 0 + u 1 + u 2) / 3) (1 / 2)

theorem config_letters_regular (n : ℕ) (hn : 1 ≤ n) :
    letterY.Regular ∧ letterX.Regular ∧ letterP.Regular ∧ letterK.Regular ∧ letterS.Regular ∧
      letterV.Regular ∧ letterT.Regular ∧ letterA.Regular ∧ ∀ m, m + 1 ≤ n → (hatLetter n m).Regular := by
  have hJ : ∀ σ : ℝ → ℝ, Continuous σ → (Letter.J (onHalf σ) (1 / 2)).Regular := by
    intro σ hσ
    refine ⟨by norm_num, by norm_num, WPA.fnRegular_interval le_rfl hσ, fun x hx => ?_⟩
    unfold onHalf at hx
    split_ifs at hx with h
    · exact ⟨h.1.le, h.2⟩
    · exact absurd rfl hx
  have hA : ∀ (d : ℕ) (K : (Fin d → ℝ) → ℝ), 1 ≤ d → Continuous K → FnSymm K →
      (Letter.A d (onSimplex K) (1 / 2)).Regular := by
    intro d K hd hK hs
    refine ⟨hd, by norm_num, by norm_num, WPA.fnRegular_simplex hd hK (1 / 2), WPA.fnSymm_simplex hs _,
      fun u hu => ?_⟩
    unfold onSimplex at hu
    split_ifs at hu with h
    · exact h
    · exact absurd rfl hu
  have hs2 : FnSymm (fun u : Fin 2 → ℝ => (u 0 + u 1) / 2) := by
    intro σ u
    have h := Equiv.sum_comp σ u
    simp only [Fin.sum_univ_two, Function.comp] at h ⊢
    rw [h]
  have hs3 : FnSymm (fun u : Fin 3 → ℝ => (u 0 + u 1 + u 2) / 3) := by
    intro σ u
    have h := Equiv.sum_comp σ u
    simp only [Fin.sum_univ_three, Function.comp] at h ⊢
    rw [h]
  refine ⟨hJ _ continuous_const, hJ _ continuous_id, hJ _ (by fun_prop), hJ _ (by fun_prop),
    hA 2 _ (by norm_num) continuous_const (fun _ _ => rfl),
    hA 2 _ (by norm_num) (by fun_prop) hs2,
    hA 3 _ (by norm_num) continuous_const (fun _ _ => rfl),
    hA 3 _ (by norm_num) (by fun_prop) hs3, fun m hm => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  refine ⟨by positivity, (div_le_one hn0).mpr hm', ?_, ?_⟩
  · by_cases hm0 : m = 0
    · subst hm0
      have e : hat n 0 = fun x => if 0 < x ∧ x ≤ 1 / (n : ℝ) then 1 - n * x else 0 := by
        funext x; simp [hat]
      rw [e]
      exact WPA.fnRegular_interval (τ := fun x : ℝ => 1 - (n : ℝ) * x) le_rfl (by fun_prop)
    · have e : hat n m = fun x => max 0 (1 - |(n : ℝ) * x - m|) := by
        funext x; simp [hat, hm0]
      rw [e]
      refine WPA.fnRegular_of_continuous (R := ((m : ℝ) + 1) / n) (by fun_prop) fun u hu i => ?_
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      have hpos : 0 < 1 - |(n : ℝ) * u 0 - m| := by
        by_contra h
        exact hu (max_eq_left (not_lt.mp h))
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
      have h1 := neg_abs_le ((n : ℝ) * u 0 - m)
      have h2 := le_abs_self ((n : ℝ) * u 0 - m)
      constructor
      · nlinarith
      · rw [le_div_iff₀ hn0]; nlinarith
  · intro x hx
    unfold hat at hx
    split_ifs at hx with h0 h1
    · subst h0
      refine ⟨h1.1.le, ?_⟩
      simpa using h1.2
    · exact absurd rfl hx
    · have hpos : 0 < 1 - |(n : ℝ) * x - m| := by
        by_contra h
        exact hx (max_eq_left (not_lt.mp h))
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      have h1 := neg_abs_le ((n : ℝ) * x - m)
      have h2 := le_abs_self ((n : ℝ) * x - m)
      constructor
      · nlinarith
      · rw [le_div_iff₀ hn0]; nlinarith

end Distinct67
end
end Src_Distinct67_Config

section Src_Distinct67_WPA_LinAlg

open Matrix
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

namespace Distinct67

namespace WPA

variable {κ : Type*} [Fintype κ]

theorem posSemidef_map_re {K : Matrix κ κ ℂ} (hK : K.PosSemidef) :
    (K.map Complex.re).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext p q
    simp only [conjTranspose_apply, map_apply, star_trivial]
    have h := congrFun (congrFun hK.isHermitian q) p
    rw [conjTranspose_apply] at h
    rw [← h, Complex.star_def, Complex.conj_re]
  · have h := hK.dotProduct_mulVec_nonneg (fun i => (v i : ℂ))
    have hre := (Complex.nonneg_iff.mp h).1
    have : star v ⬝ᵥ (K.map Complex.re *ᵥ v) =
        (star (fun i => (v i : ℂ)) ⬝ᵥ (K *ᵥ fun i => (v i : ℂ))).re := by
      simp only [dotProduct, mulVec, map_apply, star_trivial, Pi.star_apply, Complex.re_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, zero_mul]
    rw [this]
    exact hre

theorem schur_sum_nonneg {H : Matrix κ κ ℝ} (hH : H.PosSemidef) {K : Matrix κ κ ℂ} (hK : K.PosSemidef) :
    0 ≤ ∑ p, ∑ q, H p q * (K p q).re := by
  have hS := (hH.hadamard (posSemidef_map_re hK)).dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
  simpa [dotProduct, mulVec, hadamard, Finset.mul_sum] using hS

end WPA

theorem WPA.kron_vec_psd {n k : Type*} [Fintype n] [Fintype k] (A : Matrix n n ℂ) (hA : A.PosSemidef)
    (x : k → ℂ) : (Matrix.kroneckerMap (· * ·) A (Matrix.vecMulVec x (star x))).PosSemidef :=
  hA.kronecker (Matrix.posSemidef_vecMulVec_self_star x)

namespace WPA

theorem dotProduct_vecMulVec_mulVec {ι : Type*} [Fintype ι] (x v : ι → ℂ) :
    star v ⬝ᵥ (Matrix.vecMulVec x (star x) *ᵥ v) = ((‖star x ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.vecMulVec_mulVec]
  have h1 : star v ⬝ᵥ (MulOpposite.op (star x ⬝ᵥ v) • x) = (star v ⬝ᵥ x) * (star x ⬝ᵥ v) := by
    simp only [dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      Finset.sum_mul, mul_assoc]
  have h2 : star v ⬝ᵥ x = star (star x ⬝ᵥ v) := by
    rw [Matrix.star_dotProduct]
  rw [h1, h2, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem posSemidef_normSq_sub_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) :
    ((((∑ i, ‖x i‖ ^ 2 : ℝ)) : ℂ) • (1 : Matrix ι ι ℂ) - Matrix.vecMulVec x (star x)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · refine (IsHermitian.sub ?_ (Matrix.posSemidef_vecMulVec_self_star x).isHermitian)
    exact isHermitian_one.smul (Complex.conj_ofReal _)
  · rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      dotProduct_vecMulVec_mulVec]
    have hvv : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hvv, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.zero_le_real]
    have hcs : ‖star x ⬝ᵥ v‖ ≤ ∑ i, ‖x i‖ * ‖v i‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [Pi.star_apply, norm_mul, norm_star]
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖v i‖)
    have h0 : 0 ≤ ‖star x ⬝ᵥ v‖ := norm_nonneg _
    nlinarith [pow_le_pow_left₀ h0 hcs 2]

end WPA

theorem WPA.loc_trace_bound_gen {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    (A : Matrix n n ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (hA : (A + (δ : ℂ) • (1 : Matrix n n ℂ)).PosSemidef)
    (H : Matrix (n × ι) (n × ι) ℝ) (hH : H.PosSemidef) (x : ι → ℂ) :
    -(δ * H.trace * ∑ i, ‖x i‖ ^ 2) ≤ ∑ p, ∑ q, H p q * (A p.1 q.1 * x p.2 * star (x q.2)).re := by
  set N : ℝ := ∑ i, ‖x i‖ ^ 2
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => by positivity
  set K1 := Matrix.kroneckerMap (· * ·) (A + (δ : ℂ) • (1 : Matrix n n ℂ)) (Matrix.vecMulVec x (star x))
  set K2 := Matrix.kroneckerMap (· * ·) (1 : Matrix n n ℂ)
    ((N : ℂ) • (1 : Matrix ι ι ℂ) - Matrix.vecMulVec x (star x))
  have h1 : 0 ≤ ∑ p, ∑ q, H p q * (K1 p q).re := WPA.schur_sum_nonneg hH (WPA.kron_vec_psd _ hA x)
  have h2 : 0 ≤ ∑ p, ∑ q, H p q * (K2 p q).re :=
    WPA.schur_sum_nonneg hH (Matrix.PosSemidef.one.kronecker (WPA.posSemidef_normSq_sub_vecMulVec x))
  have hptc : ∀ p q : n × ι, A p.1 q.1 * x p.2 * star (x q.2) =
      K1 p q + (δ : ℂ) * K2 p q - ((δ * N : ℝ) : ℂ) * (if p = q then 1 else 0) := by
    intro p q
    simp only [K1, K2, Matrix.kroneckerMap_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, Pi.star_apply]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
    · have : p = q := Prod.ext h1 h2
      simp only [this, if_true]
      push_cast; ring
    · have : p ≠ q := fun h => h2 (by rw [h])
      simp only [h1, this, if_true, if_false, h2]
      push_cast; ring
    · have : p ≠ q := fun h => h1 (by rw [h])
      simp only [h1, this, if_false]
      push_cast; ring
    · have : p ≠ q := fun h => h1 (by rw [h])
      simp only [h1, this, if_false]
      push_cast; ring
  have hpt : ∀ p q : n × ι, (A p.1 q.1 * x p.2 * star (x q.2)).re =
      (K1 p q).re + δ * (K2 p q).re - δ * N * (if p = q then 1 else 0) := by
    intro p q
    rw [hptc p q]
    split_ifs <;> simp [Complex.add_re, Complex.sub_re]
  have hsum : ∑ p, ∑ q, H p q * (A p.1 q.1 * x p.2 * star (x q.2)).re =
      ∑ p, ∑ q, H p q * (K1 p q).re + δ * ∑ p, ∑ q, H p q * (K2 p q).re - δ * N * H.trace := by
    simp only [hpt, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum,
      Matrix.trace, Matrix.diag]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p (fun q _ hq => by rw [if_neg (Ne.symm hq)]; ring)
        (fun h => absurd (Finset.mem_univ p) h)]
      rw [if_pos rfl]
      ring
  rw [hsum]
  have : 0 ≤ δ * ∑ p, ∑ q, H p q * (K2 p q).re := mul_nonneg hδ h2
  nlinarith

namespace WPA

theorem posSemidef_add_sumNorm {n : Type*} [Fintype n] [DecidableEq n] (E : Matrix n n ℂ)
    (hE : E.IsHermitian) : (E + ((∑ j, ∑ k, ‖E j k‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  set c : ℝ := ∑ j, ∑ k, ‖E j k‖
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hE.add (isHermitian_one.smul (Complex.conj_ofReal _))) fun x => ?_
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul]
  set N : ℝ := ∑ i, ‖x i‖ ^ 2
  have hxx : star x ⬝ᵥ x = (N : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, N, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have him : (star x ⬝ᵥ (E *ᵥ x)).im = 0 := hE.im_star_dotProduct_mulVec_self x
  have hle : ‖star x ⬝ᵥ (E *ᵥ x)‖ ≤ c * N := by
    have hxj : ∀ j k, ‖x j‖ * ‖x k‖ ≤ N := by
      intro j k
      have h1 : ‖x j‖ ^ 2 ≤ N := Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ j)
      have h2 : ‖x k‖ ^ 2 ≤ N := Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ k)
      nlinarith [sq_nonneg (‖x j‖ - ‖x k‖)]
    calc ‖star x ⬝ᵥ (E *ᵥ x)‖ ≤ ∑ j, ∑ k, ‖E j k‖ * (‖x j‖ * ‖x k‖) := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)))
          rw [norm_mul, norm_mul, Pi.star_apply, norm_star]; ring
      _ ≤ ∑ j, ∑ k, ‖E j k‖ * N := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (hxj j k) (norm_nonneg _)
      _ = c * N := by simp only [c, Finset.sum_mul]
  rw [hxx, smul_eq_mul, Complex.nonneg_iff]
  constructor
  · rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    have := (Complex.abs_re_le_norm (star x ⬝ᵥ (E *ᵥ x))).trans hle
    have := neg_abs_le (star x ⬝ᵥ (E *ᵥ x)).re
    linarith
  · rw [Complex.add_im, him, ← Complex.ofReal_mul, Complex.ofReal_im]; ring

theorem posSemidef_smul_add {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n ℂ) (hG : G.PosSemidef)
    (a : ℝ) : ((a : ℂ) • G + ((max (-a) 0 * ∑ j, ∑ k, ‖G j k‖ : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_right (by linarith), zero_mul, Complex.ofReal_zero, zero_smul, add_zero]
    exact hG.smul (by exact_mod_cast ha)
  · rw [max_eq_left (by linarith)]
    have h := (posSemidef_add_sumNorm (-G) hG.isHermitian.neg).smul (a := (-a : ℝ)) (by linarith)
    have hsum : ∑ j, ∑ k, ‖(-G) j k‖ = ∑ j, ∑ k, ‖G j k‖ := by simp
    rw [hsum] at h
    convert h using 1
    ext j k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring

end WPA

end Distinct67
end
end Src_Distinct67_WPA_LinAlg

section Src_Distinct67_WPA_Hats

open MeasureTheory Filter Complex
open scoped BigOperators Real

noncomputable section

namespace Distinct67

variable {ν : ℕ}

namespace WPA

theorem un_pos {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : 2 ≤ n) : 0 < un T n := by
  unfold un
  exact div_pos (Real.log_pos (by exact_mod_cast hn)) (Real.log_pos hT)

theorem un_le_of_mem {T x : ℝ} (hT : 1 < T) {n : ℕ} (hn : n ∈ Finset.Icc 1 ⌊T ^ x⌋₊) : un T n ≤ x := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
  have hT0 : 0 < T := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  have hle : (n : ℝ) ≤ T ^ x := (Nat.le_floor_iff (Real.rpow_nonneg hT0.le x)).mp h2
  have hlog := Real.log_le_log hn0 hle
  rw [Real.log_rpow hT0] at hlog
  unfold un
  rw [div_le_iff₀ (Real.log_pos hT)]
  exact hlog

theorem lt_un_of_not_mem {T x : ℝ} (hT : 1 < T) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ∉ Finset.Icc 1 ⌊T ^ x⌋₊) :
    x < un T n := by
  have hT0 : 0 < T := by linarith
  have h2 : ⌊T ^ x⌋₊ < n := by
    by_contra h
    exact hn (Finset.mem_Icc.mpr ⟨hn1, not_lt.mp h⟩)
  have hlt : T ^ x < n := (Nat.floor_lt (Real.rpow_nonneg hT0.le x)).mp h2
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hT0 x) hlt
  rw [Real.log_rpow hT0] at hlog
  unfold un
  rw [lt_div_iff₀ (Real.log_pos hT)]
  exact hlog

theorem Icc_floor_mono {T x y : ℝ} (hT : 1 ≤ T) (hxy : x ≤ y) :
    Finset.Icc 1 ⌊T ^ x⌋₊ ⊆ Finset.Icc 1 ⌊T ^ y⌋₊ :=
  Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT hxy))

theorem two_le_of_vonMangoldt_ne_zero {n : ℕ} (h : ArithmeticFunction.vonMangoldt n ≠ 0) : 2 ≤ n := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · interval_cases n <;> simp at h
  · exact h2

theorem hat_eq {n : ℕ} (hn : 1 ≤ n) {v : ℝ} {m₀ : ℕ} (h1 : (m₀ : ℝ) < n * v) (h2 : (n : ℝ) * v ≤ m₀ + 1)
    (m : ℕ) : hat n m v = (if m = m₀ then (m₀ + 1 - n * v) else 0) +
      (if m = m₀ + 1 then (n * v - m₀) else 0) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : 0 < v := by
    have : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    by_contra h; push Not at h; nlinarith
  unfold hat
  by_cases hm0 : m = 0
  · subst hm0
    by_cases hm₀ : m₀ = 0
    · subst hm₀
      have hv1 : v ≤ 1 / (n : ℝ) := by rw [le_div_iff₀ hn0]; push_cast at h2; linarith
      rw [if_pos rfl, if_pos ⟨hv, hv1⟩, if_pos rfl, if_neg (by omega)]
      push_cast; ring
    · have hge : (1 : ℝ) ≤ m₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm₀
      have hv1 : ¬ v ≤ 1 / (n : ℝ) := by
        rw [le_div_iff₀ hn0]; linarith
      rw [if_pos rfl, if_neg (fun h => hv1 h.2), if_neg (Ne.symm hm₀), if_neg (by omega)]
      ring
  · rw [if_neg hm0]
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
    by_cases hA : m = m₀
    · subst hA
      have hne : m ≠ m + 1 := by omega
      rw [if_pos rfl, if_neg hne, add_zero, abs_of_pos (by linarith), max_eq_right (by linarith)]
      ring
    · by_cases hB : m = m₀ + 1
      · subst hB
        rw [if_neg hA, if_pos rfl, zero_add]
        push_cast
        rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        ring
      · rw [if_neg hA, if_neg hB, add_zero]
        rcases Nat.lt_or_gt_of_ne hA with h | h
        · have : (m : ℝ) + 1 ≤ m₀ := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]
          exact max_eq_left (by linarith)
        · have : (m₀ : ℝ) + 2 ≤ m := by
            have : m₀ + 2 ≤ m := by omega
            exact_mod_cast this
          rw [abs_of_nonpos (by linarith)]
          exact max_eq_left (by linarith)

theorem sum_hat {n : ℕ} (hn : 1 ≤ n) {v : ℝ} {m₀ : ℕ} (h1 : (m₀ : ℝ) < n * v) (h2 : (n : ℝ) * v ≤ m₀ + 1)
    (N : ℕ) (c : ℕ → ℝ) :
    ∑ m ∈ Finset.range N, c m * hat n m v =
      (if m₀ < N then c m₀ * (m₀ + 1 - n * v) else 0) +
        (if m₀ + 1 < N then c (m₀ + 1) * (n * v - m₀) else 0) := by
  simp only [hat_eq hn h1 h2, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Finset.range N) m₀, Finset.sum_ite_eq' (Finset.range N) (m₀ + 1)]
  simp only [Finset.mem_range]

theorem exists_node {n : ℕ} {v : ℝ} (hv : 0 < n * v) :
    ∃ m₀ : ℕ, (m₀ : ℝ) < n * v ∧ (n : ℝ) * v ≤ m₀ + 1 := by
  refine ⟨⌈(n : ℝ) * v⌉₊ - 1, ?_, ?_⟩
  · have h1 : 1 ≤ ⌈(n : ℝ) * v⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; exact hv)
    rw [Nat.cast_sub h1, Nat.cast_one]
    have := Nat.ceil_lt_add_one hv.le
    linarith
  · have h1 : 1 ≤ ⌈(n : ℝ) * v⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; exact hv)
    rw [Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]
    exact Nat.le_ceil _

theorem max_min_interp {A : ℤ} {b : ℕ} (hb : 1 ≤ b) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    max 0 (min ((A : ℝ) - t) b) = (1 - t) * max 0 (min (A : ℝ) b) + t * max 0 (min ((A : ℝ) - 1) b) := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rcases le_or_gt A 0 with hA | hA
  · have hAR : (A : ℝ) ≤ 0 := by exact_mod_cast hA
    rw [max_eq_left (min_le_of_left_le (by linarith)), max_eq_left (min_le_of_left_le hAR),
      max_eq_left (min_le_of_left_le (by linarith))]
    ring
  · have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
    rcases le_or_gt A b with hAb | hAb
    · have hAbR : (A : ℝ) ≤ b := by exact_mod_cast hAb
      rw [min_eq_left (by linarith), min_eq_left hAbR, min_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · have hAbR : (b : ℝ) + 1 ≤ A := by exact_mod_cast hAb
      rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring

theorem interp_witness {n a b : ℕ} (hn : 1 ≤ n) (ha' : a ≤ n) (hb : 1 ≤ b) {v : ℝ} (hv0 : 0 < v)
    (hv1 : v ≤ 1) :
    max 0 (min ((a : ℝ) / n - v) ((b : ℝ) / n)) =
      ∑ m ∈ Finset.range n, max 0 (min (((a : ℝ) - m) / n) ((b : ℝ) / n)) * hat n m v := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨m₀, h1, h2⟩ := exists_node (mul_pos hn0 hv0)
  rw [sum_hat hn h1 h2]
  have hm₀ : m₀ < n := by
    have : (m₀ : ℝ) < n := lt_of_lt_of_le h1 (by nlinarith)
    exact_mod_cast this
  rw [if_pos hm₀]

  have hlast : (if m₀ + 1 < n then max 0 (min (((a : ℝ) - ↑(m₀ + 1)) / n) ((b : ℝ) / n)) *
      (n * v - m₀) else 0) =
      max 0 (min (((a : ℝ) - ↑(m₀ + 1)) / n) ((b : ℝ) / n)) * (n * v - m₀) := by
    split_ifs with h
    · rfl
    · have : m₀ + 1 = n := by omega
      have hz : max 0 (min (((a : ℝ) - ↑(m₀ + 1)) / n) ((b : ℝ) / n)) = 0 := by
        rw [this]
        apply max_eq_left
        apply min_le_of_left_le
        apply div_nonpos_of_nonpos_of_nonneg _ hn0.le
        have : (a : ℝ) ≤ n := by exact_mod_cast ha'
        linarith
      rw [hz, zero_mul]
  rw [hlast]

  set t : ℝ := n * v - m₀ with ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have key := max_min_interp (A := (a : ℤ) - m₀) hb ht0 ht1
  push_cast at key
  have hscale : ∀ x : ℝ, max 0 (min (x / n) ((b : ℝ) / n)) = max 0 (min x b) / n := by
    intro x
    rw [min_div_div_right hn0.le]
    rcases le_total 0 (min x (b : ℝ)) with h | h
    · rw [max_eq_right h, max_eq_right (div_nonneg h hn0.le)]
    · rw [max_eq_left h, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hn0.le), zero_div]
  have e1 : (a : ℝ) / n - v = ((a : ℝ) - m₀ - t) / n := by rw [ht]; field_simp; ring
  have e2 : (m₀ : ℝ) + 1 - n * v = 1 - t := by rw [ht]; ring
  have e3 : ((a : ℝ) - ((m₀ + 1 : ℕ) : ℝ)) = (a : ℝ) - m₀ - 1 := by push_cast; ring
  rw [e1, e2, e3]
  simp only [hscale]
  rw [key]
  ring

end WPA

namespace WPA

theorem phiW_scale (W : Fin ν → Window) (ψ : ℝ) (j k : Fin ν) (u : ℝ) :
    phiW W ψ j k u = (ψ⁻¹ : ℂ) * phiW W 1 j k (u / ψ) := by
  simp only [phiW, Complex.ofReal_one, inv_one, one_mul, div_one]

theorem star_stepG (w y : ℝ) : star (stepG w y) = stepG w y := by
  unfold stepG
  by_cases h : y ∈ Set.Icc (-1 / 2 : ℝ) (-1 / 2 + w)
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem integral_stepG_mul (A B : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ∫ z, stepG A z * star (stepG B (z - v)) = ((max 0 (min (A - v) B) : ℝ) : ℂ) := by
  have hpt : (fun z => stepG A z * star (stepG B (z - v))) =
      Set.indicator (Set.Icc (-1 / 2 + v) (min (-1 / 2 + A) (-1 / 2 + B + v))) (fun _ => (1 : ℂ)) := by
    funext z
    rw [star_stepG]
    unfold stepG
    have e : Set.indicator (Set.Icc (-1 / 2 : ℝ) (-1 / 2 + B)) (1 : ℝ → ℂ) (z - v) =
        Set.indicator (Set.Icc (-1 / 2 + v) (-1 / 2 + B + v)) (1 : ℝ → ℂ) z := by
      by_cases h : z - v ∈ Set.Icc (-1 / 2 : ℝ) (-1 / 2 + B)
      · have h' : z ∈ Set.Icc (-1 / 2 + v) (-1 / 2 + B + v) := by
          obtain ⟨h1, h2⟩ := h; constructor <;> linarith
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
        rfl
      · have h' : z ∉ Set.Icc (-1 / 2 + v) (-1 / 2 + B + v) := by
          rintro ⟨h1, h2⟩; exact h ⟨by linarith, by linarith⟩
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    rw [e, ← Pi.mul_apply (Set.indicator _ 1) (Set.indicator _ 1) z, ← Set.inter_indicator_one,
      Set.Icc_inter_Icc, max_eq_right (by linarith)]
    rfl
  rw [hpt, MeasureTheory.integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc,
    Complex.real_smul, mul_one]
  congr 1
  rw [max_comm]
  congr 1
  rw [← min_sub_sub_right]
  congr 1 <;> ring

end WPA

theorem Jwin_eq_letter_aux (W : Fin ν → Window) (j k : Fin ν) (hreal : ∀ u, (phiW W 1 j k u).im = 0)
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Jwin W ψ T j k s = (Letter.J (fun u => if 0 < u then (phiW W 1 j k u).re else 0) 1).eval ψ T s := by
  simp only [Letter.eval, mul_one, Jwin]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
  · simp [hΛ]
  · have hu : 0 < un T n / ψ := div_pos (WPA.un_pos hT (WPA.two_le_of_vonMangoldt_ne_zero hΛ)) hψ
    rw [if_pos hu, WPA.phiW_scale]
    have hr : phiW W 1 j k (un T n / ψ) = ((phiW W 1 j k (un T n / ψ)).re : ℂ) :=
      Complex.ext (by simp) (by simp [hreal])
    rw [hr]
    simp only [Complex.ofReal_re]
    push_cast
    ring

theorem witness_expand_aux {n : ℕ} (hn : 1 ≤ n) (W : Fin ν → Window) (j k : Fin ν) {a b : ℕ}
    (ha : 1 ≤ a) (ha' : a ≤ n) (hb : 1 ≤ b) (hb' : b ≤ n)
    (hj : (W j).g = stepG ((a : ℝ) / n)) (hk : (W k).g = stepG ((b : ℝ) / n))
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Qwin W ψ T j k s =
      ∑ m ∈ Finset.range n,
          ((max 0 (min (((a : ℝ) - m) / n) ((b : ℝ) / n)) : ℝ) : ℂ) * (hatLetter n m).eval ψ T s -
        ((min (a : ℝ) b / n / 2 : ℝ) : ℂ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hphi : ∀ v : ℝ, 0 ≤ v → phiW W 1 j k v = ((max 0 (min ((a : ℝ) / n - v) ((b : ℝ) / n)) : ℝ) : ℂ) := by
    intro v hv
    simp only [phiW, inv_one, div_one, hj, hk, Complex.ofReal_one, one_mul]
    exact WPA.integral_stepG_mul _ _ hv
  have hconst : (1 / 2 : ℂ) * ∫ z, (W j).g z * star ((W k).g z) = ((min (a : ℝ) b / n / 2 : ℝ) : ℂ) := by
    have h0 := hphi 0 le_rfl
    simp only [phiW, inv_one, div_one, sub_zero, Complex.ofReal_one, one_mul] at h0
    rw [h0, max_eq_right (le_min (by positivity) (by positivity)), min_div_div_right hn0.le]
    push_cast; ring
  unfold Qwin
  rw [hconst]
  congr 1

  have hext : ∀ m ∈ Finset.range n, (hatLetter n m).eval ψ T s =
      ∑ n' ∈ Finset.Icc 1 ⌊T ^ ψ⌋₊, ((ArithmeticFunction.vonMangoldt n' * (ψ⁻¹ * hat n m (un T n' / ψ)) /
        Real.log T : ℝ) : ℂ) * (n' : ℂ) ^ (-s) := by
    intro m hm
    have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hm
    have hfrac : ψ * (((m : ℝ) + 1) / n) ≤ ψ := by
      have : ((m : ℝ) + 1) / n ≤ 1 := (div_le_one hn0).mpr hm'
      nlinarith
    simp only [hatLetter, Letter.eval]
    push_cast
    refine Finset.sum_subset (WPA.Icc_floor_mono hT.le hfrac) fun n' hn' hn'' => ?_
    have hn1 : 1 ≤ n' := (Finset.mem_Icc.mp hn').1
    have hlt := WPA.lt_un_of_not_mem hT hn1 hn''
    have hv : ((m : ℝ) + 1) / n < un T n' / ψ := by rw [lt_div_iff₀ hψ]; linarith
    have hz : hat n m (un T n' / ψ) = 0 := by
      have hnv : (m : ℝ) + 1 < n * (un T n' / ψ) := by rwa [div_lt_iff₀' hn0] at hv
      unfold hat
      split_ifs with h0 h1
      · subst h0
        exfalso
        have := h1.2
        rw [le_div_iff₀ hn0] at this
        push_cast at hnv
        linarith
      · rfl
      · rw [abs_of_pos (by linarith)]
        exact max_eq_left (by linarith)
    simp [hz]
  rw [Finset.sum_congr rfl fun m hm => by rw [hext m hm]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold Jwin
  refine Finset.sum_congr rfl fun n' hn' => ?_
  by_cases hΛ : ArithmeticFunction.vonMangoldt n' = 0
  · simp [hΛ]
  · have hu : 0 < un T n' / ψ := div_pos (WPA.un_pos hT (WPA.two_le_of_vonMangoldt_ne_zero hΛ)) hψ
    have hu1 : un T n' / ψ ≤ 1 := by
      rw [div_le_one hψ]
      have := WPA.un_le_of_mem hT hn'
      linarith
    rw [WPA.phiW_scale, hphi _ hu.le, WPA.interp_witness hn ha' hb hu hu1]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

namespace WPA

theorem interp_half {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 2) :
    1 - 2 * v = ∑ m ∈ Finset.range (n / 2), (1 - 2 * (m : ℝ) / n) * hat n m v := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hN : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
    rw [Nat.cast_div (even_iff_two_dvd.mp heven) two_ne_zero]; norm_num
  obtain ⟨m₀, h1, h2⟩ := exists_node (mul_pos hn0 hv0)
  rw [sum_hat hn1 h1 h2]
  have hm₀ : m₀ < n / 2 := by
    have : (m₀ : ℝ) < ((n / 2 : ℕ) : ℝ) := by rw [hN]; nlinarith
    exact_mod_cast this
  rw [if_pos hm₀]
  have hlast : (if m₀ + 1 < n / 2 then (1 - 2 * ((m₀ + 1 : ℕ) : ℝ) / n) * (n * v - m₀) else 0) =
      (1 - 2 * ((m₀ + 1 : ℕ) : ℝ) / n) * (n * v - m₀) := by
    split_ifs with h
    · rfl
    · have he : m₀ + 1 = n / 2 := by omega
      have : (1 - 2 * ((m₀ + 1 : ℕ) : ℝ) / n) = 0 := by
        rw [he, hN]; field_simp; ring
      rw [this, zero_mul]
  rw [hlast]
  push_cast
  field_simp
  ring

end WPA

theorem half_relation_aux {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1)
    {T : ℝ} (hT : 1 < T) (s : ℂ) :
    letterY.eval ψ T s - 2 * letterX.eval ψ T s =
      ∑ m ∈ Finset.range (n / 2), ((1 - 2 * (m : ℝ) / n : ℝ) : ℂ) * (hatLetter n m).eval ψ T s := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hext : ∀ m ∈ Finset.range (n / 2), (hatLetter n m).eval ψ T s =
      ∑ n' ∈ Finset.Icc 1 ⌊T ^ (ψ * (1 / 2))⌋₊, ((ArithmeticFunction.vonMangoldt n' *
        (ψ⁻¹ * hat n m (un T n' / ψ)) / Real.log T : ℝ) : ℂ) * (n' : ℂ) ^ (-s) := by
    intro m hm
    have hm2 : 2 * (m + 1) ≤ n := by have := Finset.mem_range.mp hm; omega
    have hm' : ((m : ℝ) + 1) / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn0]
      have : (2 : ℝ) * (m + 1) ≤ n := by exact_mod_cast hm2
      linarith
    have hfrac : ψ * (((m : ℝ) + 1) / n) ≤ ψ * (1 / 2) := mul_le_mul_of_nonneg_left hm' hψ.le
    simp only [hatLetter, Letter.eval]
    push_cast
    refine Finset.sum_subset (WPA.Icc_floor_mono hT.le hfrac) fun n' hn' hn'' => ?_
    have hn1 : 1 ≤ n' := (Finset.mem_Icc.mp hn').1
    have hlt := WPA.lt_un_of_not_mem hT hn1 hn''
    have hv : ((m : ℝ) + 1) / n < un T n' / ψ := by rw [lt_div_iff₀ hψ]; linarith
    have hz : hat n m (un T n' / ψ) = 0 := by
      have hnv : (m : ℝ) + 1 < n * (un T n' / ψ) := by rwa [div_lt_iff₀' hn0] at hv
      unfold hat
      split_ifs with h0 h1
      · subst h0
        exfalso
        have := h1.2
        rw [le_div_iff₀ hn0] at this
        push_cast at hnv
        linarith
      · rfl
      · rw [abs_of_pos (by linarith)]
        exact max_eq_left (by linarith)
    simp [hz]
  rw [Finset.sum_congr rfl fun m hm => by rw [hext m hm]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [letterY, letterX, Letter.eval]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n' hn' => ?_
  by_cases hΛ : ArithmeticFunction.vonMangoldt n' = 0
  · simp [hΛ]
  · have hu : 0 < un T n' / ψ := div_pos (WPA.un_pos hT (WPA.two_le_of_vonMangoldt_ne_zero hΛ)) hψ
    have hu1 : un T n' / ψ ≤ 1 / 2 := by
      rw [div_le_iff₀ hψ]
      have := WPA.un_le_of_mem hT hn'
      linarith
    have hon : ∀ σ : ℝ → ℝ, onHalf σ (un T n' / ψ) = σ (un T n' / ψ) := fun σ => if_pos ⟨hu, hu1⟩
    rw [hon, hon]
    have key := WPA.interp_half hn heven hu hu1
    have e : ((ArithmeticFunction.vonMangoldt n' * (ψ⁻¹ * 1) / Real.log T : ℝ) : ℂ) * (n' : ℂ) ^ (-s) -
        2 * (((ArithmeticFunction.vonMangoldt n' * (ψ⁻¹ * (un T n' / ψ)) / Real.log T : ℝ) : ℂ) *
          (n' : ℂ) ^ (-s)) =
        ((ArithmeticFunction.vonMangoldt n' * (ψ⁻¹ * (1 - 2 * (un T n' / ψ))) / Real.log T : ℝ) : ℂ) *
          (n' : ℂ) ^ (-s) := by push_cast; ring
    rw [e, key]
    push_cast
    simp only [Finset.mul_sum]
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

end Distinct67
end
end Src_Distinct67_WPA_Hats
