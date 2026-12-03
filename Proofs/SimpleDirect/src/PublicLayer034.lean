/- Public analytic layer from Kristian Muri Knausgård's Lean development "A formal proof, assuming the
   Riemann hypothesis, that at least 85.669% of the zeros of the Riemann zeta function are distinct"
   (28 November 2026, Apache-2.0), split by source section into modules for separate compilation.
   NOTICE.md reproduces the original notice and credits and records the one modified line.
   Redistributed by Michael Devine, mike@circumjovial.com, https://circumjovial.com
   SPDX-License-Identifier: Apache-2.0 -/
import PublicLayer033
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section Src_Kernel_PsiSmallGlobal

noncomputable section
open BHB BHB.Arith ReflectedSmall ReflectedConvolution PrincipalBand
open scoped BigOperators Real

namespace Kernel

private def block (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r : ℕ)
    (D S : ℝ) (a b j : ℕ) : ℂ :=
  (rd BHB.MT.kap2 g r j:ℂ)*χ (j:ZMod q)*
    ∑ p ∈ Finset.Ioc a b, (wpsi (Real.log p/D)*H ((j:ℝ)/S*p)) • primeTwist χ p

private lemma add_block (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r : ℕ)
    (D S : ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (j : ℕ) :
    block H χ g r D S a c j=block H χ g r D S a b j+block H χ g r D S b c j := by
  unfold block
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc,Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),mul_add]

private lemma blocks (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r : ℕ)
    (D S : ℝ) {b U : ℕ} (hb : 0 < b) {E : ℝ} (hE : 0 ≤ E)
    (he : ∀ a u : ℕ, b ≤ a → a < u → u ≤ U → u ≤ 2*a →
      Summable (block H χ g r D S a u) ∧ ‖∑' j, block H χ g r D S a u j‖ ≤ E) :
    Summable (block H χ g r D S b U) ∧ ‖∑' j, block H χ g r D S b U j‖ ≤ (Nat.log 2 U+1:ℕ)*E := by
  have empty {x : ℕ} (hx : x ≤ b) : block H χ g r D S b x=0 := by
    funext j; simp [block,Finset.Ioc_eq_empty_of_le hx]
  have hi (n x : ℕ) (hx : x ≤ U) (hn : x ≤ 2^n*b) :
      Summable (block H χ g r D S b x) ∧ ‖∑' j, block H χ g r D S b x j‖ ≤ (n:ℝ)*E := by
    induction n generalizing x with
    | zero =>
      rw [empty (by simpa using hn)]
      exact ⟨summable_zero,by simp⟩
    | succ n ih =>
      let a := 2^n*b
      by_cases hh : x ≤ a
      · obtain ⟨hs,hh'⟩ := ih x hx hh
        exact ⟨hs,hh'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hE)⟩
      have hax := lt_of_not_ge hh
      have hba : b ≤ a := by
        dsimp [a]; exact Nat.le_mul_of_pos_left b (by positivity)
      have hxn : x ≤ 2*a := by simpa only [a,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hn
      obtain ⟨ha,ha'⟩ := ih a (hax.le.trans hx) le_rfl
      obtain ⟨hc,hc'⟩ := he a x hba hax hx hxn
      have hf := (ha.hasSum.add hc.hasSum).congr_fun (fun j => add_block H χ g r D S hba hax.le j)
      exact ⟨hf.summable,hf.tsum_eq ▸ (norm_add_le ..).trans ((add_le_add ha' hc').trans_eq (by push_cast; ring))⟩
  exact hi (Nat.log 2 U+1) U le_rfl ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) U).le.trans
    (Nat.le_mul_of_pos_right _ hb))

theorem twisted_window {H : ℝ → ℝ} (hH : Adm H) {T h S : ℝ} (hT : 1 < T) (hh : 0 < h) (hh1 : h ≤ 1)
    (hS : 0 < S) {g r q : ℕ} (hg : 0 < g) (χ : DirichletCharacter ℂ q) :
    TW0 H (dconv (reflectedBand h T) (rd BHB.MT.kap2 g r)) (1/S) χ =
      ((1/Real.log T:ℝ):ℂ)*
      ∑' j : ℕ, block H χ g r (Real.log T) S ⌊Real.sqrt T⌋₊ ⌊T^h⌋₊ j := by
  let a := rd BHB.MT.kap2 g r
  let z := reflectedBand h T
  let D := Real.log T
  let I := Finset.Ioc ⌊Real.sqrt T⌋₊ ⌊T^h⌋₊
  have hz := reflectedBand_DB hh1 hT
  have ha := HighPrime.reduced_kap2_DB hg r
  have hD := Real.log_pos hT
  have hc : 0 < 1/S := by positivity
  rw [dconv_comm]
  obtain ⟨hs,he⟩ := TW0_dconv hH ha hz hc χ
  rw [he]
  let f := fun (v : ℕ × ℕ) => (a v.1:ℂ)*(z v.2:ℂ)*χ (v.1:ZMod q)*χ (v.2:ZMod q)*(H ((1/S)*v.1*v.2):ℂ)
  have hf : Summable f := by
    apply Summable.of_norm_bounded hs
    intro v
    simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h := mul_le_mul (χ.norm_le_one (v.1:ZMod q)) (χ.norm_le_one (v.2:ZMod q))
      (norm_nonneg _) zero_le_one
    calc
      _ = (|a v.1| *|z v.2| *|H ((1/S)*v.1*v.2)|)*(‖χ (v.1:ZMod q)‖*‖χ (v.2:ZMod q)‖) := by ring
      _ ≤ _ := by apply mul_le_of_le_one_right (by positivity); simpa using h
  change (∑' v, f v)=_
  rw [hf.tsum_prod,← tsum_mul_left]
  apply tsum_congr
  intro j
  have hi (p : ℕ) : p ∈ I ↔ Real.sqrt T < (p:ℝ) ∧ (p:ℝ) ≤ T^h := by
    simp only [I,Finset.mem_Ioc,lt_iff_not_ge,Nat.le_floor_iff (Real.sqrt_nonneg T),
      Nat.le_floor_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hT) h).le]
  have hzero (p : ℕ) (hp : p ∉ I) : f (j,p)=0 := by
    have hnp : ¬(p.Prime ∧ Real.sqrt T < (p:ℝ) ∧ (p:ℝ) ≤ T^h) := fun he => hp ((hi p).mpr he.2)
    simp [f,z,reflectedBand,hnp]
  rw [tsum_eq_sum hzero]
  unfold block
  rw [← mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hmem := (hi p).mp hp
  by_cases hpr : p.Prime
  · simp only [f,z,reflectedBand,if_pos (show p.Prime ∧ Real.sqrt T < (p:ℝ) ∧ (p:ℝ) ≤ T^h from ⟨hpr,hmem⟩),primeTwist,if_pos hpr,Complex.real_smul,
      Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,a]
    rw [show (1/S)*(j:ℝ)*p=(j:ℝ)/S*p by ring]; ring
  · simp [f,z,reflectedBand,primeTwist,hpr]

theorem small_conductors {y h : ℝ} (hy : y < 1/2) (hh : 0 < h) (hh₁ : h < 1)
    {H : ℝ → ℝ} (hH : Adm H) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in Filter.atTop,
      SCU y H T A (dconv (reflectedBand h T) BHB.MT.kap2) (C/(Real.log T)^B) := by
  let P := A+B+8
  have hP : 0 < P := by dsimp [P]; omega
  obtain ⟨C,X₀,hC,hX₀,hdy⟩ := small_conductor_series P hP H hH
  let K := 324*4^P*C
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [ReflectedLogBand.scales hh₁,Real.tendsto_log_atTop.eventually_ge_atTop (max (4^P) (1/h)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually_ge_atTop X₀] with T hsc hbig hx
  obtain ⟨hL,hX,hXT,hT₀⟩ := hsc
  let L := Real.log T
  let D := L
  let b := ⌊Real.sqrt T⌋₊
  let U := ⌊T^h⌋₊
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have hT := (Real.log_nonneg_iff hT₀).mp hL₀.le
  have hT₁ : 1 < T := (Real.log_pos_iff hT₀.le).mp hL₀
  have h4L : (4:ℝ)^P ≤ L := (le_max_left ..).trans hbig
  have hD : 1 ≤ D := hL
  have hX' : T^h ≤ T/(2*Real.pi) := by simpa [heightScale,Real.exp_log hT₀] using hX
  have hU : (U:ℝ) ≤ T^h := Nat.floor_le (Real.rpow_pos_of_pos hT₀ _).le
  have hUT := hU.trans (hX.trans hXT)
  have hbs : T^(1/4:ℝ) ≤ (b:ℝ) := by
    have he : T^(1/4:ℝ)*T^(1/4:ℝ)=Real.sqrt T := by
      rw [← Real.rpow_add hT₀,Real.sqrt_eq_rpow]; norm_num
    have h₁ : 2 ≤ T^(1/4:ℝ) := by linarith
    have hf := Nat.lt_floor_add_one (Real.sqrt T)
    change T^(1/4:ℝ) ≤ (⌊Real.sqrt T⌋₊:ℝ)
    nlinarith only [he,h₁,hf,mul_nonneg (by linarith : 0 ≤ T^(1/4:ℝ)-1) (by linarith : 0 ≤ T^(1/4:ℝ)-2)]
  have hb : 0 < b := by exact_mod_cast (Real.rpow_pos_of_pos hT₀ (1/4:ℝ)).trans_le hbs
  have hJ : ((Nat.log 2 U+1:ℕ):ℝ) ≤ 3*L := by
    rcases Nat.eq_zero_or_pos U with hu|hu
    · rw [hu]; simp; dsimp [L]; linarith
    · have hv : (2:ℝ)^(Nat.log 2 U) ≤ T := (show (2:ℝ)^(Nat.log 2 U) ≤ U by exact_mod_cast Nat.pow_log_le_self 2 hu.ne').trans hUT
      have hl := Real.log_le_log (by positivity) hv
      rw [Real.log_pow] at hl
      have ht := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 U))
      push_cast; dsimp [L]; linarith
  intro g r q χ hg hr hq hqL hcap hχ
  have hR : ((g*r*q:ℕ):ℝ) ≤ T := hcap.trans ((Real.rpow_le_rpow_of_exponent_le hT (by linarith : y ≤ 1)).trans_eq (Real.rpow_one T))
  have hgr : ((g*r:ℕ):ℝ) ≤ Real.sqrt T := by
    apply (show ((g*r:ℕ):ℝ) ≤ (g*r*q:ℕ) by exact_mod_cast Nat.le_mul_of_pos_right (g*r) (by omega : 0 < q)).trans
    rw [Real.sqrt_eq_rpow]; exact hcap.trans (Real.rpow_le_rpow_of_exponent_le hT hy.le)
  have hgT : (g:ℝ) ≤ T := (show (g:ℝ) ≤ (g*r*q:ℕ) by exact_mod_cast
    ((Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right (g*r) (by omega : 0 < q)))).trans hR
  have hqr : (q:ℝ)*r ≤ T := by
    have hn : q*r ≤ g*r*q := by simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.le_mul_of_pos_left (q*r) hg
    exact (show (q:ℝ)*r ≤ (g*r*q:ℕ) by exact_mod_cast hn).trans hR
  let S := (q:ℝ)*r*T/(2*Real.pi)
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast hr
  have hS : 0 < S := by dsimp [S]; positivity
  have hS₁ : S ≤ (q:ℝ)*r*T := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
  have hS₂ : S ≤ T^2 := hS₁.trans (by nlinarith only [mul_le_mul_of_nonneg_right hqr hT₀.le])
  have hUS : (U:ℝ) ≤ S := by
    have hqr₁ : (1:ℝ) ≤ (q:ℝ)*r := by exact_mod_cast Nat.mul_pos (by omega : 0 < q) hr
    exact hU.trans (hX'.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left hT₀.le hqr₁) (by positivity)))
  let E := K*((q:ℝ)*r*T)/L^(B+1)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlocal (a u : ℕ) (hba : b ≤ a) (hau : a < u) (hu : u ≤ U) (hua : u ≤ 2*a) :
      Summable (block H χ g r D S a u) ∧ ‖∑' j, block H χ g r D S a u j‖ ≤ E := by
    have hax : T^(1/4:ℝ) ≤ (a:ℝ) := hbs.trans (by exact_mod_cast hba)
    have ha₀ : (0:ℝ) < a := (Real.rpow_pos_of_pos hT₀ _).trans_le hax
    have ha₁ : (1:ℝ) ≤ a := by linarith
    have hla := Real.log_le_log (Real.rpow_pos_of_pos hT₀ _) hax
    rw [Real.log_rpow hT₀] at hla
    have hl : L ≤ 4*Real.log a := by dsimp [L]; linarith
    have hla₀ : 0 < Real.log a := by linarith
    have hq' : (q:ℝ) ≤ Real.log a^P := by
      rw [Real.rpow_natCast] at hqL
      have he : L^A*4^P ≤ L^P := (mul_le_mul_of_nonneg_left h4L (pow_nonneg hL₀.le A)).trans
        (by rw [← pow_succ]; exact pow_le_pow_right₀ hL (by dsimp [P]; omega))
      have hpow := pow_le_pow_left₀ hL₀.le hl P
      rw [mul_pow] at hpow
      apply hqL.trans
      exact (le_of_mul_le_mul_right (he.trans (hpow.trans_eq (mul_comm ..))) (by positivity : 0 < (4:ℝ)^P))
    have hYu : 1 ≤ S/a := (one_le_div ha₀).mpr ((show (a:ℝ) ≤ U by exact_mod_cast hau.le.trans hu).trans hUS)
    have hlogu : Real.log u ≤ D := by
      have hu' : (u:ℝ) ≤ T^h := (show (u:ℝ) ≤ U by exact_mod_cast hu).trans hU
      have hz := Real.log_le_log (by exact_mod_cast (hb.trans_le (hba.trans hau.le))) hu'
      rw [Real.log_rpow hT₀] at hz
      dsimp only [D,L]; nlinarith [mul_le_mul_of_nonneg_right hh₁.le hL₀.le]
    have hd := hdy a (hx.trans hax) q (by omega) hq' χ (SC9.primitive_ne_one hq hχ) g r a u D (S/a) hg
      le_rfl hau (by exact_mod_cast hua) hD hlogu hYu
    have hcancel : (a:ℝ)*(S/a)=S := by field_simp
    rw [hcancel] at hd
    refine ⟨hd.1,(norm_tsum_le_tsum_norm hd.1.norm).trans (hd.2.trans ?_)⟩
    have hglog : 1+Real.log g ≤ 2*L := by
      have := Real.log_le_log (by exact_mod_cast hg) hgT; dsimp [L]; linarith
    have hylog : 1+Real.log (S/a) ≤ 3*L := by
      have hz := Real.log_le_log (div_pos hS ha₀) ((div_le_self hS.le ha₁).trans hS₂)
      rw [Real.log_pow] at hz; dsimp [L]; push_cast at hz; linarith
    have hden : L^(B+7) ≤ (4:ℝ)^P * (Real.log a)^P := by
      rw [← mul_pow]
      exact (pow_le_pow_right₀ hL (by dsimp [P]; omega)).trans (pow_le_pow_left₀ hL₀.le hl P)
    have hratio : S/Real.log a^P ≤ (4:ℝ)^P*((q:ℝ)*r*T)/L^(B+7) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_le_mul hS₁ hden (by positivity) (by positivity)
      nlinarith only [hh]
    calc
      _ ≤ C*(2*L)^2*((4:ℝ)^P*((q:ℝ)*r*T)/L^(B+7))*(3*L)^4 := by
        rw [mul_div_assoc]
        apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [Real.log_natCast_nonneg g]) hglog 2) hC.le)
          hratio (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity [Real.log_nonneg hYu]) hylog 4)
          (by positivity) (by positivity)
      _ = E := by dsimp only [E,K]; rw [pow_add,pow_succ]; field_simp; ring
  obtain ⟨_,hwin⟩ := blocks H χ g r D S hb hE hlocal
  rw [reduce_coeff T h hg hr hgr]
  have hsc : 2*Real.pi/((q:ℝ)*r*T)=1/S := by dsimp [S]; field_simp
  rw [hsc,twisted_window hH hT₁ hh hh₁.le hS hg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg zero_le_one hL₀.le)]
  have hw : 1 ≤ wt g r := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hg))) (one_le_pow₀ (one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hr)))
  apply (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hL₀).mpr hL)).trans
  apply hwin.trans
  apply (mul_le_mul_of_nonneg_right hJ hE).trans
  calc
    _ = (3*K/L^B)*((q:ℝ)*r*T) := by dsimp [E]; rw [pow_succ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hw) (by positivity)

end Kernel
end
end Src_Kernel_PsiSmallGlobal

section Src_Kernel_PsiHighBand

noncomputable section
open BHB BHB.Arith PrincipalBand ReflectedExplicit ReflectedArithmetic ReflectedConvolution
open scoped BigOperators Real

namespace Kernel

private lemma dev_bound (w : Weight) {y h : ℝ} (hy : 0 < y) (hy' : y < 1/2) (hh : 0 < h)
    (hh₁ : h < 1) (hband : h ≤ 1-3*eps y) {s : ℤ} (hs : s=1 ∨ s= -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in Filter.atTop,
      DevSum w.h y T (dconv (reflectedBand h T) BHB.MT.kap2) s ≤ C*T := by
  have hH := adm_hside w hs
  obtain ⟨M,T₀,j,hM,hdev⟩ := DevSum_le_of_SCU_LCU w hy hy' hs
  obtain ⟨V,c,hV,hlarge⟩ := large_conductors hy hy' hh hband hH
  let n := j+c+1
  let A := 2*n
  let B := 2*A+j
  obtain ⟨U,hU,hsmall⟩ := small_conductors hy' hh hh₁ hH A B
  have hε : 0 < eps y := by unfold eps; linarith
  obtain ⟨T₁,_,hpow⟩ := eventually_rpow_neg_mul_log_pow_le hε n
  refine ⟨M*(U+2*V),by positivity,?_⟩
  filter_upwards [ReflectedLogBand.scales hh₁,Filter.eventually_ge_atTop T₀,Filter.eventually_ge_atTop T₁,
    hlarge,hsmall] with T hsc ht hT₁ hl hs'
  obtain ⟨hL,_,_,hT₀⟩ := hsc
  let L := Real.log T
  have hL₀ : 0 < L := by dsimp only [L]; linarith
  have ht' : 1 < T := (Real.log_pos_iff hT₀.le).mp hL₀
  have hG : DB 2 1 BHB.MT.kap2 := by
    have hr : rd BHB.MT.kap2 1 1=BHB.MT.kap2 := by funext m; simp [rd]
    simpa [hr] using HighPrime.reduced_kap2_DB (g:=1) (by decide) 1
  have hdb := (reflectedBand_DB hh₁.le ht').dconv hG (by norm_num) (by norm_num)
  have hA : 1 ≤ (A:ℝ) := by exact_mod_cast (show 1 ≤ A by dsimp [A,n]; omega)
  have he := hdev T ht _ _ _ A (U/L^B) (V*L^c) hdb hA (by positivity) (by positivity) hs' hl
  apply he.trans
  have hxp : L^(2*(A:ℝ))=L^(2*A) := by rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  have hxn : L^(-((A:ℝ)/2))=(L^n)⁻¹ := by
    rw [Real.rpow_neg hL₀.le,show (A:ℝ)/2=n by dsimp [A]; push_cast; ring,Real.rpow_natCast]
  have he₁ : L^j*(U/L^B*L^(2*A))=U := by dsimp only [B]; rw [pow_add]; field_simp
  have he₂ : L^j*(V*L^c*(L^n)⁻¹)=V/L := by dsimp only [n]; rw [pow_succ,pow_add]; field_simp
  have he₃ : L^j*(V*L^c*(T^(-eps y)*L))=V*(T^(-eps y)*L^n) := by dsimp only [n]; rw [pow_succ,pow_add]; ring
  change M*T*L^j*(U/L^B*L^(2*(A:ℝ))+V*L^c*(L^(-((A:ℝ)/2))+T^(-eps y)*L)) ≤ _
  rw [hxp,hxn]
  calc
    _ = M*T*(L^j*(U/L^B*L^(2*A))+L^j*(V*L^c*(L^n)⁻¹)+L^j*(V*L^c*(T^(-eps y)*L))) := by ring
    _ = M*T*(U+V/L+V*(T^(-eps y)*L^n)) := by rw [he₁,he₂,he₃]
    _ ≤ M*T*(U+V+V) := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (le_refl U) (div_le_self hV.le hL)) (mul_le_of_le_one_right hV.le (hpow T hT₁))) (by positivity)
    _ = _ := by ring

theorem nonprincipal_bound (w : Weight) (F : ℝ → ℝ) {y h : ℝ} (hy : 0 < y) (hy' : y < 1/2)
    (hh : 0 < h) (hh₁ : h < 1) (hband : h ≤ 1-3*eps y) (hFb : ∀ u ∈ Set.Icc 0 y, |F u| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in Filter.atTop, ‖nonprincipal w F T y (1/2) h‖ ≤ C*T := by
  obtain ⟨A,hA,ha⟩ := dev_bound w hy hy' hh hh₁ hband (Or.inl rfl)
  obtain ⟨B,hB,hb⟩ := dev_bound w hy hy' hh hh₁ hband (Or.inr rfl)
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb,Filter.eventually_gt_atTop (1:ℝ)] with T h₁ h₂ hT
  exact (norm_nonprincipal_le w F hT y h hFb).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Kernel
end
end Src_Kernel_PsiHighBand

section Src_Kernel_PsiCovered

noncomputable section
open LowBand ShortProbe.RealResidual PrincipalBand ReflectedExplicit ReflectedInput ReflectedCovered

namespace Kernel

end Kernel
end
end Src_Kernel_PsiCovered

section Src_Kernel_PsiDerivative

noncomputable section
open BHB BHB.Red PrincipalBand ReflectedExplicit ReflectedDerivative
open scoped BigOperators

namespace Kernel

def twist (z T : ℝ) (s : ℂ) :=
  poly (Krange theta T) (mollifier (taper z) (Real.log T)) s*
    (starRingEnd ℂ) (poly (band (Real.log T) (1/2) topExponent) (plabel topExponent (Real.log T)) s)

def highPrimes (T : ℝ) := poly (band (Real.log T) (1/2) topExponent) (plabel topExponent (Real.log T))


end Kernel
end
end Src_Kernel_PsiDerivative

section Src_Kernel_PsiStrip

noncomputable section
open LowBand ReflectedDerivative ShortProbe.RealResidual PrincipalBand ReflectedStrip

namespace Kernel

end Kernel
end
end Src_Kernel_PsiStrip

section Src_Kernel_PsiTail

noncomputable section
open Filter Topology Complex FejerPrimeMoments PrincipalBand
open scoped BigOperators ArithmeticFunction Real

namespace Kernel

private def primes (r T : ℝ) := (indices (T^r)).filter Nat.Prime
private def powers (T : ℝ) := (indices (T^topExponent)).filter (fun n => ¬n.Prime)
def residualSet (r T : ℝ) := powers T ∪ (primes (1/2) T \ primes r T)
def tailAmplitude (T : ℝ) (n : ℕ) := TMA.lamCoeff n*wpsi (Real.log n/Real.log T)/Real.log T

private lemma sub_indices {a b T : ℝ} (hab : a ≤ b) (hT : 1 ≤ T) :
    indices (T^a) ⊆ indices (T^b) :=
  Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT hab))

private lemma support (r : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    residualSet r T ⊆ indices (T^topExponent) := by
  intro n hn
  rcases Finset.mem_union.mp hn with h|h
  · exact (Finset.mem_filter.mp h).1
  · exact sub_indices (by norm_num [topExponent] : (1/2:ℝ)≤topExponent) hT
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1

private def mass (r T : ℝ) := (∑ n ∈ primes r T, Λ n^2/n)/Real.log T^2

open BHB LowBand ReflectedDerivative

private def term (T : ℝ) (s : ℂ) (n : ℕ) :=
  ((Λ n/Real.log T*wpsi (Real.log n/Real.log T):ℝ):ℂ)*(n:ℂ)^(-s)

private lemma primes_eq (r T : ℝ) : primeSet r T=primes r T := by
  ext n
  simp only [primeSet,primes,indices,Krange,ymol,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_,hn⟩,hp⟩; exact ⟨⟨hp.two_le,hn⟩,hp⟩
  · rintro ⟨⟨_,hn⟩,hp⟩; exact ⟨⟨hp.pos,hn⟩,hp⟩

private lemma primeAt_eq {T : ℝ} (hT : 0 < T) (r : ℝ) :
    PrimeLabelPrefix.primesAt (Real.log T) r=primes r T := by
  rw [← primes_eq,PrimeLabelPrefix.primesAt,primeSet,ReflectedPrincipal.below,← Real.rpow_def_of_pos hT]
  exact congrArg (Finset.filter Nat.Prime) (Finset.Icc_succ_left_eq_Ioc ..).symm

private lemma split_tail {T r : ℝ} (hT : 1 < T) (hr : r ≤ 1/2) (s : ℂ) :
    probePsi T s-(primePoly wpsi r T s+highPrimes T s)=
    ∑ n ∈ residualSet r T, term T s n := by
  let f := term T s
  have hfull : probePsi T s=∑ n ∈ indices (T^topExponent), f n := by
    unfold probePsi
    have hid (n : ℕ) : (((Λ n/Real.log T)*wpsi (Real.log n/Real.log T):ℝ):ℂ)*(n:ℂ)^(-s)=f n := rfl
    simp only [hid]
    symm
    apply Finset.sum_subset (Finset.Icc_subset_Icc_left (by decide : 1 ≤ 2))
    intro n hn hni
    have hone : n=1 := by
      have ha := Finset.mem_Icc.mp hn
      by_contra he
      exact hni (Finset.mem_Icc.mpr ⟨by omega,ha.2⟩)
    simp [f,term,hone]
  have hlow : primePoly wpsi r T s=∑ n ∈ primes r T, f n := by
    unfold primePoly
    rw [primes_eq]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only [f,term,vcoef]
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2]
  have hhigh : highPrimes T s=∑ n ∈ primes topExponent T \ primes (1/2) T, f n := by
    unfold highPrimes poly band
    rw [primeAt_eq (zero_lt_one.trans hT),primeAt_eq (zero_lt_one.trans hT)]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only [f,term,plabel]
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2]
  have hsub {a b : ℝ} (hab : a ≤ b) : primes a T ⊆ primes b T :=
    Finset.filter_subset_filter _ (sub_indices hab hT.le)
  have hdis : Disjoint (powers T) (primes (1/2) T \ primes r T) :=
    Finset.disjoint_left.mpr (fun n hn hm => (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2)
  rw [hfull,hlow,hhigh,residualSet,Finset.sum_union hdis]
  have he₁ := Finset.sum_filter_add_sum_filter_not (indices (T^topExponent)) Nat.Prime f
  change (∑ n ∈ primes topExponent T,f n)+(∑ n ∈ powers T,f n)=_ at he₁
  have he₂ := Finset.sum_sdiff (f:=f) (hsub hr)
  have he₃ := Finset.sum_sdiff (f:=f) (hsub (by norm_num [topExponent] : (1/2:ℝ)≤topExponent))
  change _=(∑ n ∈ powers T,f n)+(∑ n ∈ primes (1/2) T \ primes r T,f n)
  linear_combination -he₁-he₂-he₃

private lemma phase {T r : ℝ} (hT : 1 < T) (hr : r ≤ 1/2) {s : ℂ} (hs : s.re=1/2) :
    (starRingEnd ℂ) (probePsi T s-(primePoly wpsi r T s+highPrimes T s))=
      polynomial (residualSet r T) (tailAmplitude T) T 1 s := by
  rw [split_tail hT hr,map_sum,polynomial]
  apply Finset.sum_congr rfl
  intro n hn
  have hn₀ : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp (support r hT.le hn)).1
  dsimp only [term]
  rw [FejerMultiplicity.on_line_power hs hn₀,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,← Complex.exp_conj]
  have he : TMA.phase T 1 s (TMA.lamOf T 1 n)=
      Complex.exp ((starRingEnd ℂ) (-Complex.I*(s.im:ℂ)*(Real.log n:ℂ))) := by
    unfold TMA.phase TMA.lamOf
    congr 1
    simp only [map_mul,map_neg,Complex.conj_I,neg_neg,Complex.conj_ofReal]
    push_cast
    field_simp [(Real.log_pos hT).ne']
  rw [he,← mul_assoc]
  congr 1
  push_cast [tailAmplitude,TMA.lamCoeff]
  ring

end Kernel
end
end Src_Kernel_PsiTail

section Src_Kernel_PsiFull

noncomputable section
open Filter ShortProbe.RealResidual ReflectedStrip ReflectedDerivative ReflectedTail
open scoped BigOperators

namespace Kernel

end Kernel
end
end Src_Kernel_PsiFull

section Src_Kernel_PsiTestGeneric

noncomputable section
open Complex MeasureTheory Real Set Filter Topology Zeta23 PrincipalBand
open scoped BigOperators ComplexConjugate

namespace Kernel

structure TestProfile (v : ℝ → ℝ) (L : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 v
  even : ∀ u, v (-u) = v u
  supp : ∀ u, v u ≠ 0 → |u| ≤ L/2

end Kernel
end
end Src_Kernel_PsiTestGeneric

section Src_Kernel_PsiProfile

noncomputable section
open Complex MeasureTheory Real Set Filter Topology Zeta23 PrincipalBand
open scoped BigOperators ComplexConjugate

namespace Kernel

def A0 (L x : ℝ) : ℝ := if |x| ≤ L then L * Kpsi (|x|/L) else 0

end Kernel
end
end Src_Kernel_PsiProfile

section Src_Kernel_PsiMultiplicity

noncomputable section
open Complex MeasureTheory Real Set Filter Topology Zeta23 PrincipalBand
open scoped BigOperators ComplexConjugate

namespace Kernel

end Kernel
end
end Src_Kernel_PsiMultiplicity

section Src_Kernel_PsiResidual

noncomputable section
open Filter MultiplicityProbe ShortProbe ShortProbe.RealResidual
open scoped BigOperators

namespace Kernel

def value (a w : ℂ) : ℂ :=
  ⟨1713021/4000000-(14/25)*w.re-(48/125)*a.re, -(14/25)*w.im-(48/125)*a.im⟩

def centerYpsi : ℝ := 630589002213/3062500000000

end Kernel
end
end Src_Kernel_PsiResidual

section Src_Kernel_PsiVariance

noncomputable section
open Complex Real Filter Topology MeasureTheory MultiplicityProbe FejerPrimeMoments ShortProbe
  ShortProbe.RealResidual
open scoped BigOperators

namespace Kernel

end Kernel
end
end Src_Kernel_PsiVariance

section Src_Kernel_PsiConstants

noncomputable section
open LowBand ShortProbe.RealResidual PrincipalBand

namespace Kernel

end Kernel
end
end Src_Kernel_PsiConstants

section Src_Kernel_PsiMoments

noncomputable section
open Filter ShortProbe ShortProbe.RealResidual ReflectedStrip

namespace Kernel

def shift : ℝ := (123/20)*(1713021/4000000)-centerU-(59/100)*centerYpsi

theorem expand (a w u : ℂ) :
    MultiplicityProbe.sq (value a w+((20/123:ℝ):ℂ)*(u-(centerU:ℂ)-((59/100)*centerYpsi:ℝ)))=
      (20/123)^2*‖(861/250:ℂ)*w-u-(shift:ℂ)‖^2+(48/125)^2*‖a‖^2-
      (2*(48/125)*shift*(20/123))*a.re+(2*(48/125)*(20/123))*(a*(starRingEnd ℂ) ((861/250:ℂ)*w-u)).re := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [MultiplicityProbe.sq,value,shift,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.re_ofNat,Complex.im_ofNat,Complex.conj_re,
    Complex.conj_im,sub_zero]
  ring

end Kernel
end
end Src_Kernel_PsiMoments

section Src_Kernel_PsiRecord

noncomputable section
open ShortProbe ShortProbe.RealResidual

namespace KernelRecord

end KernelRecord
end
end Src_Kernel_PsiRecord

section Src_D9_Vocab

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

abbrev θ : ℝ := ShortProbe.RealResidual.lengthExponent

abbrev βc : ℝ := 9999999 / 20000000

def fU (x : ℝ) : ℝ := 1 - x / 5 - 9 * x ^ 2 / 20

def xs (T : ℝ) (n : ℕ) : ℝ := Real.log n / Real.log T

abbrev cU (T : ℝ) (p : ℕ) : ℝ := vcoef fU T p

def pairSet (T : ℝ) : Finset ℕ :=
  ((primeSet θ T ×ˢ primeSet θ T).filter (fun x => x.1 < x.2)).image (fun x => x.1 * x.2)

def ycoef (T : ℝ) (n : ℕ) : ℝ :=
  if n ∈ pairSet T then 2 * cU T n.minFac * cU T (n / n.minFac) else 0

def pairGt (T : ℝ) : Finset ℕ := (pairSet T).filter (fun n => T ^ βc < (n : ℝ))

def dirPoly (S : Finset ℕ) (c : ℕ → ℝ) (s : ℂ) : ℂ := ∑ n ∈ S, (c n : ℂ) * (n : ℂ) ^ (-s)

namespace VocabAux

theorem minFac_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p * q).minFac = p ∧ p * q / (p * q).minFac = q := by
  have hm : (p * q).minFac = p := by
    have hne : p * q ≠ 1 := by
      have h4 : 2 * 2 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
      omega
    have hpr : (p * q).minFac.Prime := Nat.minFac_prime hne
    have hle : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
    rcases (Nat.Prime.dvd_mul hpr).mp (Nat.minFac_dvd _) with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hpr hp).mp h
    · have := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h
      omega
  refine ⟨hm, ?_⟩
  rw [hm]
  exact Nat.mul_div_cancel_left q hp.pos

theorem mem_pairSet_iff {T : ℝ} {n : ℕ} : n ∈ pairSet T ↔
    ∃ p ∈ primeSet θ T, ∃ q ∈ primeSet θ T, p < q ∧ n = p * q := by
  unfold pairSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨p, q, ⟨⟨hp, hq⟩, hpq⟩, rfl⟩
    exact ⟨p, hp, q, hq, hpq, rfl⟩
  · rintro ⟨p, hp, q, hq, hpq, rfl⟩
    exact ⟨p, q, ⟨⟨hp, hq⟩, hpq⟩, rfl⟩

theorem pair_spec {T : ℝ} {n : ℕ} (hn : n ∈ pairSet T) :
    n.minFac ∈ primeSet θ T ∧ n / n.minFac ∈ primeSet θ T ∧ n.minFac < n / n.minFac ∧
      n = n.minFac * (n / n.minFac) := by
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_pairSet_iff.mp hn
  obtain ⟨h1, h2⟩ := minFac_pair (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq
  rw [h2, h1]
  exact ⟨hp, hq, hpq, rfl⟩

theorem ycoef_pair {T : ℝ} {p q : ℕ} (hp : p ∈ primeSet θ T) (hq : q ∈ primeSet θ T) (hpq : p < q) :
    ycoef T (p * q) = 2 * cU T p * cU T q := by
  have hmem : p * q ∈ pairSet T := mem_pairSet_iff.mpr ⟨p, hp, q, hq, hpq, rfl⟩
  obtain ⟨h1, h2⟩ := minFac_pair (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq
  unfold ycoef
  rw [if_pos hmem, h2, h1]

theorem pair_injOn (T : ℝ) : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
    ((primeSet θ T ×ˢ primeSet θ T).filter (fun x => x.1 < x.2) : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx hy
  have hx' := minFac_pair (Finset.mem_filter.mp hx.1.1).2 (Finset.mem_filter.mp hx.1.2).2 hx.2
  have hy' := minFac_pair (Finset.mem_filter.mp hy.1.1).2 (Finset.mem_filter.mp hy.1.2).2 hy.2
  simp only at hxy
  rw [hxy] at hx'
  exact Prod.ext (hx'.1.symm.trans hy'.1) (hx'.2.symm.trans hy'.2)

theorem cU_bounds {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p ∈ primeSet θ T) :
    0 ≤ cU T p ∧ cU T p ≤ Real.log p / Real.log T ∧ Real.log p / Real.log T ≤ θ := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hT0 : 0 < T := by linarith
  have hmem := (Finset.mem_filter.mp hp).1
  have h1 : 1 ≤ p := BHB.Red.one_le_of_mem_Krange hmem
  have h2 : (p : ℝ) ≤ T ^ θ := BHB.Red.le_of_mem_Krange hT0.le hmem
  have hp0 : (0 : ℝ) < p := by exact_mod_cast h1
  have hlogp : Real.log p ≤ θ * Real.log T := by
    have := Real.log_le_log hp0 h2
    rwa [Real.log_rpow hT0] at this
  have hc : cU T p = Real.log p / Real.log T * fU (Real.log p / Real.log T) := rfl
  have hx0 : 0 ≤ Real.log p / Real.log T := div_nonneg (Real.log_natCast_nonneg p) hL.le
  have hxθ : Real.log p / Real.log T ≤ θ := by rw [div_le_iff₀ hL]; exact hlogp
  have hθ : θ = 4999999 / 10000000 := rfl
  refine ⟨?_, ?_, hxθ⟩
  · rw [hc]
    refine mul_nonneg hx0 ?_
    unfold fU
    have hx1 : Real.log p / Real.log T ≤ 1 / 2 := by rw [hθ] at hxθ; linarith
    nlinarith
  · rw [hc]
    refine mul_le_of_le_one_right hx0 ?_
    unfold fU
    nlinarith

theorem cU_le_half {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p ∈ primeSet θ T) : cU T p ≤ 1 / 2 := by
  obtain ⟨-, h1, h2⟩ := cU_bounds hT hp
  have hθ : θ = 4999999 / 10000000 := rfl
  rw [hθ] at h2
  linarith

end VocabAux

theorem mem_pairSet {T : ℝ} {n : ℕ} : n ∈ pairSet T ↔
    ∃ p ∈ primeSet θ T, ∃ q ∈ primeSet θ T, p < q ∧ n = p * q :=
  VocabAux.mem_pairSet_iff

theorem pair_minFac {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p * q).minFac = p ∧ p * q / (p * q).minFac = q :=
  VocabAux.minFac_pair hp hq hpq

theorem ycoef_abs_le {T : ℝ} (hT : 2 ≤ T) (n : ℕ) : |ycoef T n| ≤ 1 / 2 := by
  have hT1 : 1 < T := by linarith
  by_cases hn : n ∈ pairSet T
  · obtain ⟨hp, hq, -, -⟩ := VocabAux.pair_spec hn
    have a0 := (VocabAux.cU_bounds hT1 hp).1
    have b0 := (VocabAux.cU_bounds hT1 hq).1
    have a1 := VocabAux.cU_le_half hT1 hp
    have b1 := VocabAux.cU_le_half hT1 hq
    have hy : ycoef T n = 2 * cU T n.minFac * cU T (n / n.minFac) := if_pos hn
    rw [hy, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) a0) b0)]
    nlinarith [mul_le_mul a1 b1 b0 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · have hy : ycoef T n = 0 := if_neg hn
    rw [hy, abs_zero]
    norm_num

theorem sum_ycoef_le : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∑ n ∈ pairSet T, |ycoef T n| / n ≤ C := by
  refine ⟨2 * (θ + (Real.log 4 + 4) / Real.log 2) ^ 2, fun T hT => ?_⟩
  have hT1 : 1 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos hT1
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : 0 ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith
  have hnn : ∀ p ∈ primeSet θ T, 0 ≤ cU T p / p := fun p hp =>
    div_nonneg (VocabAux.cU_bounds hT1 hp).1 (Nat.cast_nonneg p)
  have hP0 : 0 ≤ ∑ p ∈ primeSet θ T, cU T p / p := Finset.sum_nonneg hnn
  have hP : ∑ p ∈ primeSet θ T, cU T p / p ≤ θ + (Real.log 4 + 4) / Real.log 2 := by
    have hm := LowBand.BoundsAux.sum_primeSet_log_div_le (a := θ)
      (by norm_num [θ, ShortProbe.RealResidual.lengthExponent]) hT1.le
    calc ∑ p ∈ primeSet θ T, cU T p / p
        ≤ ∑ p ∈ primeSet θ T, (Real.log p / p) / Real.log T := by
          refine Finset.sum_le_sum fun p hp => ?_
          calc cU T p / p ≤ (Real.log p / Real.log T) / p :=
                div_le_div_of_nonneg_right (VocabAux.cU_bounds hT1 hp).2.1 (Nat.cast_nonneg p)
            _ = (Real.log p / p) / Real.log T := by ring
      _ = (∑ p ∈ primeSet θ T, Real.log p / p) / Real.log T := (Finset.sum_div _ _ _).symm
      _ ≤ (θ * Real.log T + (Real.log 4 + 4)) / Real.log T := div_le_div_of_nonneg_right hm hL.le
      _ = θ + (Real.log 4 + 4) / Real.log T := by field_simp
      _ ≤ θ + (Real.log 4 + 4) / Real.log 2 := by
          have := div_le_div_of_nonneg_left hK0 hl2 hL2
          linarith
  unfold pairSet
  rw [Finset.sum_image (VocabAux.pair_injOn T)]
  calc ∑ x ∈ (primeSet θ T ×ˢ primeSet θ T).filter (fun x => x.1 < x.2),
        |ycoef T (x.1 * x.2)| / ((x.1 * x.2 : ℕ) : ℝ)
      = ∑ x ∈ (primeSet θ T ×ˢ primeSet θ T).filter (fun x => x.1 < x.2),
          2 * (cU T x.1 / x.1 * (cU T x.2 / x.2)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨hx1, hpq⟩ := Finset.mem_filter.mp hx
        obtain ⟨hp, hq⟩ := Finset.mem_product.mp hx1
        rw [VocabAux.ycoef_pair hp hq hpq, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (VocabAux.cU_bounds hT1 hp).1) (VocabAux.cU_bounds hT1 hq).1)]
        push_cast
        ring
    _ ≤ ∑ x ∈ primeSet θ T ×ˢ primeSet θ T, 2 * (cU T x.1 / x.1 * (cU T x.2 / x.2)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ => ?_
        obtain ⟨hp, hq⟩ := Finset.mem_product.mp hx
        exact mul_nonneg (by norm_num) (mul_nonneg (hnn _ hp) (hnn _ hq))
    _ = 2 * ((∑ p ∈ primeSet θ T, cU T p / p) * (∑ q ∈ primeSet θ T, cU T q / q)) := by
        rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
    _ ≤ 2 * (θ + (Real.log 4 + 4) / Real.log 2) ^ 2 := by
        nlinarith [mul_le_mul hP hP hP0 (hP0.trans hP)]

def fext (P : ℝ → ℝ) (θ' x : ℝ) : ℝ := if x ≤ θ' then ptaper P θ' x else 0

def Iext (P : ℝ → ℝ) (θ' x : ℝ) : ℝ := if x ≤ θ' then ∫ t in x..θ', ptaper P θ' t else 0

def density2 (P : ℝ → ℝ) (θ' u₁ u₂ : ℝ) : ℝ :=
  (fext P θ' 0 * (1/2 - (u₁+u₂) + (u₁+u₂)^2/2 - (u₁^2+u₂^2)) + (1 - (u₁+u₂)) * Iext P θ' 0)
  - (fext P θ' u₁ * (1/2 - u₂ + u₂^2/2 - u₂^2) + (1 - u₂) * Iext P θ' u₁)
  - (fext P θ' u₂ * (1/2 - u₁ + u₁^2/2 - u₁^2) + (1 - u₁) * Iext P θ' u₂)
  + (fext P θ' (u₁+u₂) * (1/2) + Iext P θ' (u₁+u₂))

def crossConst2 (P f : ℝ → ℝ) (θ' s₀ : ℝ) : ℝ :=
  ∫ u₁ in (0:ℝ)..s₀, ∫ u₂ in (0:ℝ)..s₀, f u₁ * f u₂ * density2 P θ' u₁ u₂

def C₂ : ℝ := crossConst2 taper78 fU θ θ

def Zcross (w : BHB.Weight) (T : ℝ) (A : ℂ → ℂ) : ℂ :=
  zsum w.h T (fun s => deriv riemannZeta s * BmolP taper78 θ T s * (starRingEnd ℂ) (A s))

def dataU : LowBand.Data where
  P := taper78
  f := fU
  θ := θ
  s₀ := θ
  hP := by unfold taper78; fun_prop
  hf := by unfold fU; fun_prop
  hθ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  hθ' := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  hs := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  hs' := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]

end D9
end
end Src_D9_Vocab

section Src_D9_GData

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

structure GData where
  S : ℝ → Finset ℕ
  v : ℝ → ℕ → ℝ
  h : ℝ
  hh : 0 < h
  hh₁ : h < 1
  hS : ∀ T, 2 ≤ T → S T ⊆ Krange h T
  hv : ∀ T n, n ∉ S T → v T n = 0
  M : ℝ
  hM : 0 ≤ M ∧ ∀ T, 2 ≤ T → ∀ n, |v T n| ≤ M
  hτ : ∀ T, ∀ n ∈ S T, n.divisors.card ≤ 4
  hsum : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∑ n ∈ S T, |v T n| / n ≤ C

def diagCoef (T : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
    if m * k = n then bcoefP taper78 θ T k * dco (Xtr T) m else 0

def forwCoef (T : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
    if m * k ∣ n then bcoefP taper78 θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0

namespace GData
variable (D : GData)

def V (T : ℝ) (s : ℂ) : ℂ := dirPoly (D.S T) (D.v T) s

def ZV (w : BHB.Weight) (T : ℝ) : ℂ := Zcross w T (D.V T)

def LinVp (w : BHB.Weight) (T : ℝ) : ℂ :=
  ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
    ∑' M : ℕ, (acoefV k n M : ℂ) * wtwo w.h T ((M : ℝ) * n / k)

def AV (T : ℝ) (k u : ℕ) : ℝ := ∑ n ∈ D.S T, if n ∣ u then D.v T n * acoefV k n (u / n) else 0

def LinV (w : BHB.Weight) (T : ℝ) : ℂ :=
  ∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
    ∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)

def MainV (w : BHB.Weight) (T : ℝ) : ℂ :=
  ∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k / k : ℝ) : ℂ) *
    ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)

def Gdiag (w : BHB.Weight) (T : ℝ) : ℂ :=
  Gam w T 1 * ((∑ n ∈ D.S T, D.v T n / n * diagCoef T n : ℝ) : ℂ)

def Forw (w : BHB.Weight) (T : ℝ) : ℂ :=
  ((T : ℂ) * w.k 0) * ((∑ n ∈ D.S T, D.v T n / n * forwCoef T n : ℝ) : ℂ)

def PhiSum (β : Betas) (T : ℝ) : ℝ := ∑ n ∈ D.S T, D.v T n / n * Phi dataU β T n

end GData

namespace GDataAux

theorem pair_bounds {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : n ∈ pairSet T) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ (2 * θ) := by
  obtain ⟨p, hp, q, hq, -, rfl⟩ := mem_pairSet.mp hn
  have hp1 := BHB.Red.one_le_of_mem_Krange (Finset.mem_filter.mp hp).1
  have hq1 := BHB.Red.one_le_of_mem_Krange (Finset.mem_filter.mp hq).1
  have hpT := BHB.Red.le_of_mem_Krange hT.le (Finset.mem_filter.mp hp).1
  have hqT := BHB.Red.le_of_mem_Krange hT.le (Finset.mem_filter.mp hq).1
  refine ⟨le_trans (by norm_num) (Nat.mul_le_mul hp1 hq1), ?_⟩
  push_cast
  rw [two_mul, Real.rpow_add hT]
  exact mul_le_mul hpT hqT (Nat.cast_nonneg q) (Real.rpow_nonneg hT.le _)

theorem mem_Krange_of {h T : ℝ} {n : ℕ} (h1 : 1 ≤ n) (h2 : (n : ℝ) ≤ T ^ h) :
    n ∈ Krange h T :=
  Finset.mem_Icc.mpr ⟨h1, Nat.le_floor (by simpa [ymol] using h2)⟩

theorem card_divisors_le {T : ℝ} {n : ℕ} (hn : n ∈ pairSet T) : n.divisors.card ≤ 4 := by
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_pairSet.mp hn
  have hpp := (Finset.mem_filter.mp hp).2
  have hqq := (Finset.mem_filter.mp hq).2
  have hcop : p.Coprime q := (Nat.coprime_primes hpp hqq).mpr hpq.ne
  rw [Nat.Coprime.card_divisors_mul hcop, hpp.divisors, hqq.divisors]
  exact Nat.mul_le_mul Finset.card_le_two Finset.card_le_two

theorem ite_abs_le (S : Finset ℕ) {T : ℝ} (hT : 2 ≤ T) (n : ℕ) :
    |(if n ∈ S then ycoef T n else 0)| ≤ 2 := by
  split_ifs
  · exact (ycoef_abs_le hT n).trans (by norm_num)
  · simp

theorem hsum_of (S : ℝ → Finset ℕ) (hS : ∀ T, S T ⊆ pairSet T) :
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∑ n ∈ S T, |(if n ∈ S T then ycoef T n else 0)| / n ≤ C := by
  obtain ⟨C, hC⟩ := sum_ycoef_le
  refine ⟨C, 2, fun T hT => ?_⟩
  calc ∑ n ∈ S T, |(if n ∈ S T then ycoef T n else 0)| / n = ∑ n ∈ S T, |ycoef T n| / n :=
        Finset.sum_congr rfl fun n hn => by rw [if_pos hn]
    _ ≤ ∑ n ∈ pairSet T, |ycoef T n| / n :=
        Finset.sum_le_sum_of_subset_of_nonneg (hS T) fun n _ _ => by positivity
    _ ≤ C := hC T hT

end GDataAux

def longData : GData where
  S := pairGt
  v := fun T n => if n ∈ pairGt T then ycoef T n else 0
  h := 2 * θ
  hh := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  hh₁ := by norm_num [θ, ShortProbe.RealResidual.lengthExponent]
  hS := fun T hT n hn => GDataAux.mem_Krange_of
    (GDataAux.pair_bounds (by linarith) (Finset.mem_filter.mp hn).1).1
    (GDataAux.pair_bounds (by linarith) (Finset.mem_filter.mp hn).1).2
  hv := fun T n hn => by simp [hn]
  M := 2
  hM := ⟨by norm_num, fun T hT n => GDataAux.ite_abs_le (pairGt T) hT n⟩
  hτ := fun T n hn => GDataAux.card_divisors_le (Finset.mem_filter.mp hn).1
  hsum := GDataAux.hsum_of pairGt fun T => Finset.filter_subset _ _

def ylong (T : ℝ) (n : ℕ) : ℝ := if n ∈ pairGt T then ycoef T n else 0

end D9
end
end Src_D9_GData

section Src_D9_Short_Split

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace ShortRed

variable (D : GData)

def cc (T : ℝ) (k m n : ℕ) : ℝ := bcoefP taper78 θ T k * dco (Xtr T) m * D.v T n

def tri (T : ℝ) (F : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ n ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T), F k m n

def ccs (T : ℝ) (k m n : ℕ) : ℂ := ((cc D T k m n / Real.sqrt ((m : ℝ) * k * n) : ℝ) : ℂ)

def ZD (w : Weight) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))

def Zp (w : Weight) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => ptr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))

def ZE (w : Weight) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => Etr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))

def PoleV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  (cc D T k m n : ℂ) * (Hc w (I / (2 * T)) / (n : ℂ) + Hc w (-I / (2 * T)) / ((m : ℂ) * k))

def GamV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  ccs D T k m n * Gam w T ((m : ℝ) * k / n)

def GoffV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  if m * k = n then 0 else ccs D T k m n * Gam w T ((m : ℝ) * k / n)

def PsV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  ccs D T k m n * Pside w T ((m : ℝ) * k / n)

def ReflV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  ccs D T k m n * ∑' ℓ : ℕ, ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) *
    ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ))))

def pois (T : ℝ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
    ∑' ℓ : ℕ, (Λ ℓ : ℂ) * F k (ℓ * n)

def J0V (w : Weight) (T : ℝ) : ℂ := pois D T fun k N => Iterm1 w T k N 0

def JneV (w : Weight) (T : ℝ) : ℂ :=
  pois D T fun k N => ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k N j

def LsumV (w : Weight) (T : ℝ) : ℂ :=
  pois D T fun k N => ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k N j

theorem θ_pos : 0 < θ := dataU.hθ
theorem θ_lt : θ < 1 / 2 := dataU.hθ'

theorem exists_MP : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, |taper78 x| ≤ M ∧ |deriv taper78 x| ≤ M :=
  dataU.exists_MP

theorem abs_b_le' {M : ℝ} (hM : ∀ x ∈ Set.Icc (0:ℝ) 1, |taper78 x| ≤ M) {T : ℝ} (hT : 1 < T) {k : ℕ}
    (hk : k ∈ Krange θ T) : |bcoefP taper78 θ T k| ≤ M :=
  abs_b_le dataU hM hT hk

theorem norm_B_le' : ∃ C : ℝ, ∀ T ≥ (2:ℝ), ∀ t : ℝ, ‖BmolP taper78 θ T (1/2 + t*I)‖ ≤ C * T ^ (θ/2) :=
  norm_B_le dataU

theorem sums_k' : ∃ C : ℝ, ∀ T ≥ (2:ℝ), ∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| ≤ C * T ^ θ ∧
    ∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| / k ≤ C * Real.log T :=
  sums_k dataU

theorem mem_S {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) : 1 ≤ n ∧ (n : ℝ) ≤ T ^ D.h := by
  have h := D.hS T hT hn
  exact ⟨one_le_of_mem_Krange h, le_of_mem_Krange (by linarith) h⟩

theorem norm_V_le {T : ℝ} (hT : 2 ≤ T) (t : ℝ) : ‖D.V T (1/2 + t*I)‖ ≤ 2 * D.M * T ^ (D.h/2) := by
  show ‖∑ n ∈ D.S T, (D.v T n : ℂ) * (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖ ≤ _
  exact BoundsAux.norm_sum_le_of_subset (by linarith) D.hM.1 (D.hS T hT) (D.v T)
    (fun n _ => D.hM.2 T hT n) t

theorem sums_v (η : ℝ) (hη : 0 < η) : ∃ C T₀ : ℝ, 0 ≤ C ∧ 2 ≤ T₀ ∧ ∀ T ≥ T₀,
    ∑ n ∈ D.S T, |D.v T n| / n ≤ C ∧ ∑ n ∈ D.S T, |D.v T n| * (n:ℝ) ^ (-(1+η)) ≤ C ∧
    ∑ n ∈ D.S T, |D.v T n| ≤ C * T ^ D.h := by
  obtain ⟨C, T₀, hC⟩ := D.hsum
  have hM0 := D.hM.1
  refine ⟨max C D.M, max T₀ 2, le_max_of_le_right hM0, le_max_right _ _, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have h1 : ∑ n ∈ D.S T, |D.v T n| / n ≤ max C D.M := (hC T hTT).trans (le_max_left _ _)
  refine ⟨h1, le_trans (Finset.sum_le_sum fun n hn => ?_) h1, ?_⟩
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_S D hT2 hn).1
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · have hc : ((D.S T).card : ℝ) ≤ T ^ D.h :=
      (Nat.cast_le.mpr (Finset.card_le_card (D.hS T hT2))).trans (BHB.Red.BD.card_Krange_le hT0.le)
    calc ∑ n ∈ D.S T, |D.v T n| ≤ ∑ n ∈ D.S T, D.M := Finset.sum_le_sum fun n _ => D.hM.2 T hT2 n
      _ = (D.S T).card * D.M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T ^ D.h * D.M := mul_le_mul_of_nonneg_right hc hM0
      _ ≤ max C D.M * T ^ D.h := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT0.le _)

theorem norm_BV_le (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
    ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ C * T ^ ((θ + D.h) / 2) := by
  obtain ⟨CB, hCB⟩ := norm_B_le'
  have hM0 := D.hM.1
  refine ⟨|CB| * (2 * D.M), mul_nonneg (abs_nonneg _) (by linarith), fun T hT ρ => ?_⟩
  have hT0 : 0 < T := by linarith
  have h1 := hCB T hT (ρ : ℂ).im
  have h2 := norm_V_le D hT (ρ : ℂ).im
  rw [← zero_eq hRH ρ] at h1 h2
  have h1' : ‖BmolP taper78 θ T ρ‖ ≤ |CB| * T ^ (θ / 2) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  rw [norm_mul, Complex.norm_conj]
  have hV0 : 0 ≤ 2 * D.M * T ^ (D.h / 2) := mul_nonneg (by linarith) (Real.rpow_nonneg hT0.le _)
  calc ‖BmolP taper78 θ T ρ‖ * ‖D.V T ρ‖ ≤ (|CB| * T ^ (θ / 2)) * (2 * D.M * T ^ (D.h / 2)) :=
        mul_le_mul h1' h2 (norm_nonneg _) (by positivity)
    _ = |CB| * (2 * D.M) * T ^ ((θ + D.h) / 2) := by
        rw [add_div, Real.rpow_add hT0]; ring

theorem summable_pieces (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (Dtr (Xtr T) ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (ptr (Xtr T) ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (Etr (Xtr T) ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  obtain ⟨M, -, hM⟩ := norm_BV_le D hRH
  refine ⟨?_, ?_, ?_⟩
  · refine summable_zsum_of_poly w hT
      (F := fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
      (M := (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * (M * T ^ ((θ + D.h) / 2))) 0 fun ρ => ?_
    rw [pow_zero, mul_one]
    show ‖Dtr (Xtr T) ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    exact mul_le_mul (S1Aux.norm_Dtr_le (Xtr T) (S1Aux.zero_re hRH ρ)) (hM T hT ρ) (norm_nonneg _)
      (Finset.sum_nonneg fun m _ => dco_nonneg _ m)
  · obtain ⟨C, hC⟩ := norm_ptr_le 0
    refine summable_zsum_of_poly w hT
      (F := fun s => ptr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
      (M := (C * Real.sqrt (Xtr T) * Real.log (Xtr T)) * (M * T ^ ((θ + D.h) / 2))) 0 fun ρ => ?_
    have h := hC (Xtr T) hX (ρ : ℂ).im
    rw [← zero_eq hRH ρ, pow_zero, div_one] at h
    rw [pow_zero, mul_one]
    show ‖ptr (Xtr T) ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    exact mul_le_mul h (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h)
  · obtain ⟨C, hC⟩ := Etr_poly
    refine summable_zsum_of_poly w hT
      (F := fun s => Etr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
      (M := C * (M * T ^ ((θ + D.h) / 2))) 2 fun ρ => ?_
    have h := hC T hT (ρ : ℂ).im
    rw [← zero_eq hRH ρ] at h
    show ‖Etr (Xtr T) ρ * BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    calc ‖Etr (Xtr T) ρ‖ * ‖BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
        ≤ (C * (1 + |(ρ : ℂ).im|) ^ 2) * (M * T ^ ((θ + D.h) / 2)) :=
          mul_le_mul h (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h)
      _ = C * (M * T ^ ((θ + D.h) / 2)) * (1 + |(ρ : ℂ).im|) ^ 2 := by ring

theorem DBV_eq (T : ℝ) (s : ℂ) :
    Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)
      = ∑ i ∈ D.S T ×ˢ (Krange θ T ×ˢ Mrange (Xtr T)),
          (cc D T i.2.1 i.2.2 i.1 : ℂ) *
            (((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s))) := by
  have hV : (starRingEnd ℂ) (D.V T s)
      = ∑ n ∈ D.S T, (D.v T n : ℂ) * (starRingEnd ℂ) ((n : ℂ) ^ (-s)) := by
    simp only [GData.V, dirPoly, map_sum, map_mul, Complex.conj_ofReal]
  have h3 : Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)
      = (∑ n ∈ D.S T, (D.v T n : ℂ) * (starRingEnd ℂ) ((n : ℂ) ^ (-s)))
        * ((∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) * (k : ℂ) ^ (-s))
          * (∑ m ∈ Mrange (Xtr T), (dco (Xtr T) m : ℂ) * (m : ℂ) ^ (-s))) := by
    rw [hV]
    simp only [Dtr, BmolP]
    ring
  rw [h3, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  unfold cc
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  push_cast
  ring

theorem ZV_split (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    D.ZV w T = -ZD D w T + Zp D w T + ZE D w T := by
  obtain ⟨h1, h2, h3⟩ := summable_pieces D hRH w hT
  unfold GData.ZV Zcross ZD Zp ZE zsum
  rw [← tsum_neg, ← (h1.neg).tsum_add h2, ← ((h1.neg).add h2).tsum_add h3]
  refine tsum_congr fun ρ => ?_
  dsimp only
  rw [deriv_zeta_eq (Xtr T) (ρ : ℂ)]
  ring

theorem norm_Zp_le (hRH : RiemannHypothesis) (w : Weight) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖Zp D w T‖ ≤ C * T ^ (3/4 + (θ + D.h)/2 - 2) * Real.log T := by
  obtain ⟨C, hC⟩ := norm_ptr_le 4
  obtain ⟨M, hM0, hM⟩ := norm_BV_le D hRH
  obtain ⟨Z, hZ⟩ := zero_sum_low w
  refine ⟨|C| * (3 / 2) * M * |Z|, 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  have hlogX : 0 ≤ Real.log (Xtr T) := Real.log_nonneg (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = |C| * Real.sqrt (Xtr T) * Real.log (Xtr T) * (M * T ^ ((θ + D.h) / 2)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(fun s => ptr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)) (ρ : ℂ)‖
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
    calc ‖ptr (Xtr T) ρ‖ * ‖BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
        ≤ (|C| * Real.sqrt (Xtr T) * Real.log (Xtr T) / (1 + |(ρ : ℂ).im|) ^ 4)
            * (M * T ^ ((θ + D.h) / 2)) :=
          mul_le_mul h' (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h')
      _ = K / (1 + |(ρ : ℂ).im|) ^ 4 := by rw [hK]; ring
  obtain ⟨hs, hle⟩ := hZ T hT
  have hsumm : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 4) * w.h ((ρ : ℂ).im / T)) :=
    (hs.mul_left K).congr fun ρ => by ring
  have h1 := (norm_zsum_le w
    (F := fun s => ptr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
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
    _ = |C| * (3 / 2) * M * |Z| * T ^ (3/4 + (θ + D.h)/2 - 2) * Real.log T := by
        rw [hK, sqrt_Xtr hT0, log_Xtr hT0, Real.rpow_sub hT0, Real.rpow_add hT0, Real.rpow_two]
        field_simp

theorem norm_ZE_le (hRH : RiemannHypothesis) (w : Weight) : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ‖ZE D w T‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := Etr_small 3
  obtain ⟨C₂, hC₂⟩ := Etr_poly
  obtain ⟨D₀, hD₀⟩ := zero_sum_poly w 0
  obtain ⟨D₂, hD₂⟩ := zero_sum_poly w 2
  obtain ⟨D₃, hD₃⟩ := zero_sum_tail w 2 1
  obtain ⟨M, hM0, hM⟩ := norm_BV_le D hRH
  refine ⟨M * (|C₁| * |D₀|) + M * (|C₂| * |D₃|), 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hlogT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT0]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ ((θ + D.h) / 2) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huT : u ≤ T := by
    rw [hu]
    calc T ^ ((θ + D.h) / 2) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith [θ_lt, D.hh₁])
      _ = T := Real.rpow_one T
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = M * u * (|C₁| / T ^ 3) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = M * u * |C₂| := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(fun s => Etr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s)) (ρ : ℂ)‖
        ≤ (fun s : ℂ => a + b * ((1 + |s.im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |s.im| then 1 else 0))) (ρ : ℂ) := by
    intro ρ
    have hB : ‖BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ M * u := by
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
      calc ‖Etr (Xtr T) ρ‖ * ‖BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
          ≤ (|C₂| * (1 + |(ρ : ℂ).im|) ^ 2) * (M * u) :=
            mul_le_mul h' hB (norm_nonneg _) ((norm_nonneg _).trans h')
        _ = b * (1 + |(ρ : ℂ).im|) ^ 2 := by rw [hb]; ring
        _ ≤ a + b * (1 + |(ρ : ℂ).im|) ^ 2 := le_add_of_nonneg_left ha0
    · have h := hC₁ T hT (ρ : ℂ).im (not_lt.mp hγ)
      rw [← zero_eq hRH ρ] at h
      have h' : ‖Etr (Xtr T) ρ‖ ≤ |C₁| / T ^ 3 :=
        h.trans (div_le_div_of_nonneg_right (le_abs_self C₁) (by positivity))
      rw [if_neg hγ, mul_zero, mul_zero, add_zero]
      calc ‖Etr (Xtr T) ρ‖ * ‖BmolP taper78 θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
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
  have h1 := (norm_zsum_le w
    (F := fun s => Etr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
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

theorem ZD_eq_tri (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    ZD D w T = tri D T fun k m n => ccs D T k m n * Kx w.h T ((m:ℝ) * k / n) := by
  have hT0 : 0 < T := by linarith
  have hN : ∀ i ∈ D.S T ×ˢ (Krange θ T ×ˢ Mrange (Xtr T)), 1 ≤ i.2.2 * i.2.1 ∧ 1 ≤ i.1 := by
    intro i hi
    obtain ⟨hp, hkm⟩ := Finset.mem_product.mp hi
    obtain ⟨hk, hm⟩ := Finset.mem_product.mp hkm
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ?_ ?_), (mem_S D hT hp).1⟩
    · exact Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1
    · exact Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
  have hfun : (fun s => Dtr (Xtr T) s * BmolP taper78 θ T s * (starRingEnd ℂ) (D.V T s))
      = fun s => ∑ i ∈ D.S T ×ˢ (Krange θ T ×ˢ Mrange (Xtr T)),
          (cc D T i.2.1 i.2.2 i.1 : ℂ) *
            (((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s))) :=
    funext (DBV_eq D T)
  unfold ZD
  rw [hfun, S1Aux.zsum_finset_sum w.h T (D.S T ×ˢ (Krange θ T ×ˢ Mrange (Xtr T)))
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

theorem ZD_eq (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    ZD D w T = PoleV D w T + GamV D w T - PsV D w T := by
  have hT0 : 0 < T := by linarith
  rw [ZD_eq_tri D hRH w hT]
  unfold PoleV GamV PsV tri
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_S D hT hp).1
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

end ShortRed

end D9
end
end Src_D9_Short_Split

section Src_D9_Short_Gamma

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace ShortRed

variable (D : GData)

theorem kappa_lt_gap (hD : D.h < 1 / 2) (κ : ℝ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, κ * (T ^ D.h + 1) < T := by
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
  have hrp : T ^ D.h ≤ s := by
    rw [hs, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hT1 hD.le
  have hrp0 : 0 ≤ T ^ D.h := Real.rpow_nonneg hT0 _
  calc κ * (T ^ D.h + 1) ≤ |κ| * (T ^ D.h + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity)
    _ ≤ |κ| * (2 * s) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg κ)
    _ = (2 * |κ|) * s := by ring
    _ < s * s := mul_lt_mul_of_pos_right hκs (by linarith)
    _ = T := by rw [← hs2]; ring

theorem fwd_hasSum (w : Weight) {T : ℝ} (hT : 0 < T) {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hgap : w.kappa * ((n:ℝ) + 1) < T) :
    HasSum (fun ℓ : ℕ => ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ))
      (if m * k ∣ n then ((Λ (n / (m * k)) / Real.sqrt ((n / (m * k) : ℕ) : ℝ) : ℝ) : ℂ)
        * ((T : ℂ) * w.k 0) else 0) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hx : 0 < (m:ℝ) * k / n := by positivity
  have hmk : 0 < m * k := Nat.mul_pos hm hk
  have hpt : ∀ ℓ : ℕ, ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ)
      = if ℓ * (m * k) = n then ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * ((T : ℂ) * w.k 0) else 0 := by
    intro ℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · have hℓR : (0:ℝ) < ℓ := by exact_mod_cast hℓ
      have hN : 0 < ℓ * (m * k) := Nat.mul_pos hℓ hmk
      have hNR : (0:ℝ) < ((ℓ * (m * k) : ℕ) : ℝ) := by exact_mod_cast hN
      have hlog : Real.log ℓ + Real.log ((m:ℝ) * k / n)
          = Real.log ((ℓ * (m * k) : ℕ) : ℝ) - Real.log n := by
        rw [← Real.log_mul hℓR.ne' hx.ne', ← Real.log_div hNR.ne' hnR.ne']
        congr 1
        push_cast
        ring
      unfold Fpk
      rw [hlog]
      split_ifs with h
      · rw [h, sub_self, mul_zero]
      · have hκ : w.kappa < |T * (Real.log ((ℓ * (m * k) : ℕ) : ℝ) - Real.log n)| := by
          have hg := FejerPrimeMoments.integer_gap hn hN (fun e => h e.symm)
          rw [abs_mul, abs_of_pos hT, abs_sub_comm]
          calc w.kappa < T * (1 / ((n:ℝ) + 1)) := by
                rw [mul_one_div, lt_div_iff₀ (by positivity)]; exact hgap
            _ ≤ T * |Real.log n - Real.log ((ℓ * (m * k) : ℕ) : ℝ)| :=
                mul_le_mul_of_nonneg_left hg hT.le
        have hz : w.k (T * (Real.log ((ℓ * (m * k) : ℕ) : ℝ) - Real.log n)) = 0 :=
          TMA.Kernel.k_eq_zero_of_lt w.toHeightWeight hκ
        rw [hz, mul_zero, mul_zero]
  have hs := hasSum_single (f := fun ℓ : ℕ => if ℓ * (m * k) = n then
      ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * ((T : ℂ) * w.k 0) else 0) (n / (m * k)) (fun ℓ hℓ => by
    rw [if_neg]
    intro h
    apply hℓ
    rw [← h, Nat.mul_div_cancel _ hmk])
  convert hs using 1
  · exact funext hpt
  · by_cases hd : m * k ∣ n
    · rw [if_pos hd, if_pos (Nat.div_mul_cancel hd)]
    · rw [if_neg hd, if_neg (fun h => hd (Dvd.intro_left _ h))]

theorem Forw_eq_tri (w : Weight) (T : ℝ) : D.Forw w T = tri D T fun k m n =>
    (((if m * k ∣ n then bcoefP taper78 θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0)
      * (D.v T n / n) : ℝ) : ℂ) * ((T : ℂ) * w.k 0) := by
  unfold GData.Forw tri forwCoef
  rw [mul_comm]
  simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm (D.v T n / (n : ℝ))]

theorem PsV_eq (w : Weight) (hD : D.h < 1 / 2) : ∃ T₀ : ℝ, ∀ T ≥ T₀,
    PsV D w T = ReflV D w T + D.Forw w T := by
  obtain ⟨T₀, hT₀1, hT₀⟩ := kappa_lt_gap D hD w.kappa
  refine ⟨max T₀ 2, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  rw [Forw_eq_tri D w T]
  unfold PsV ReflV tri
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hn1, hnT⟩ := mem_S D hT2 hn
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hkR : (0:ℝ) < k := by exact_mod_cast hk1
  have hmR : (0:ℝ) < m := by exact_mod_cast hm1
  have hn1R : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hnR : (0:ℝ) < n := by linarith
  have hx : 0 < (m:ℝ) * k / n := by positivity
  have hgap : w.kappa * ((n:ℝ) + 1) < T := by
    have h1 := hT₀ T hTT
    have h2 := w.kappa_pos
    nlinarith
  have hfw := fwd_hasSum w hT0 hk1 hm1 hn1 hgap
  have hR : ∀ ℓ : ℕ, ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (-Real.log ℓ)
      = ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) *
        ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ)))) := by
    intro ℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · have hℓR : (0:ℝ) < ℓ := by exact_mod_cast hℓ
      unfold Fpk
      rw [← div_div, Real.log_div hx.ne' hℓR.ne', neg_add_eq_sub]
  have hRs : Summable (fun ℓ : ℕ => ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) *
      ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ))))) := by
    apply summable_of_ne_finset_zero
      (s := Finset.range (⌊(m : ℝ) * k * Real.exp (w.kappa / T)⌋₊ + 1))
    intro ℓ hℓ
    rw [Finset.mem_range, not_lt] at hℓ
    have hℓ' : (m : ℝ) * k * Real.exp (w.kappa / T) < ℓ :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hℓ)
    have hnℓ : (ℓ : ℝ) ≤ (n : ℝ) * ℓ := le_mul_of_one_le_left (Nat.cast_nonneg _) hn1R
    have hnℓ' : (m : ℝ) * k * Real.exp (w.kappa / T) < (n : ℝ) * ℓ := hℓ'.trans_le hnℓ
    have hn0 : (0 : ℝ) < (n : ℝ) * ℓ := lt_trans (by positivity) hnℓ'
    have hz : w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ))) = 0 := by
      refine PO.bump_log_eq_zero (Bump.ofWeight w) hT0 (by positivity) (Or.inl ?_)
      rw [div_lt_iff₀ hn0, Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
      exact hnℓ'
    simp only [hz, mul_zero]
  have hsplit : Pside w T ((m:ℝ) * k / n)
      = (if m * k ∣ n then ((Λ (n / (m * k)) / Real.sqrt ((n / (m * k) : ℕ) : ℝ) : ℝ) : ℂ)
          * ((T : ℂ) * w.k 0) else 0)
        + ∑' ℓ : ℕ, ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) *
          ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ)))) := by
    unfold Pside
    simp_rw [mul_add, hR]
    rw [hfw.summable.tsum_add hRs, hfw.tsum_eq]
  have hfwd : ccs D T k m n * (if m * k ∣ n then
        ((Λ (n / (m * k)) / Real.sqrt ((n / (m * k) : ℕ) : ℝ) : ℝ) : ℂ) * ((T : ℂ) * w.k 0) else 0)
      = (((if m * k ∣ n then bcoefP taper78 θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0)
          * (D.v T n / n) : ℝ) : ℂ) * ((T : ℂ) * w.k 0) := by
    by_cases hd : m * k ∣ n
    · rw [if_pos hd, if_pos hd]
      set ℓ₀ := n / (m * k) with hℓ₀
      have hℓ : ℓ₀ * (m * k) = n := Nat.div_mul_cancel hd
      have hℓR' : (ℓ₀ : ℝ) * ((m : ℝ) * k) = n := by exact_mod_cast hℓ
      have hsq : Real.sqrt ((m:ℝ) * k * n) * Real.sqrt (ℓ₀ : ℝ) = n := by
        rw [← Real.sqrt_mul (by positivity)]
        have e : (m:ℝ) * k * n * ℓ₀ = (n:ℝ) * n := by
          calc (m:ℝ) * k * n * ℓ₀ = ((ℓ₀ : ℝ) * ((m : ℝ) * k)) * n := by ring
            _ = (n:ℝ) * n := by rw [hℓR']
        rw [e]
        exact Real.sqrt_mul_self hnR.le
      have hreal : cc D T k m n / Real.sqrt ((m:ℝ) * k * n) * (Λ ℓ₀ / Real.sqrt (ℓ₀ : ℝ))
          = bcoefP taper78 θ T k * dco (Xtr T) m * Λ ℓ₀ * (D.v T n / n) := by
        rw [div_mul_div_comm, hsq]
        unfold cc
        ring
      unfold ccs
      rw [← mul_assoc, ← Complex.ofReal_mul, hreal]
    · rw [if_neg hd, if_neg hd, mul_zero, zero_mul, Complex.ofReal_zero, zero_mul]
  dsimp only
  rw [hsplit, mul_add, hfwd, add_comm]

theorem GamV_eq (w : Weight) {T : ℝ} (hT : 2 ≤ T) : GamV D w T = D.Gdiag w T + GoffV D w T := by
  have hdiag : D.Gdiag w T = tri D T fun k m n => if m * k = n then
      (((bcoefP taper78 θ T k * dco (Xtr T) m) * (D.v T n / n) : ℝ) : ℂ) * Gam w T 1 else 0 := by
    unfold GData.Gdiag tri diagCoef
    rw [mul_comm]
    simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [mul_comm (D.v T n / (n : ℝ))]
    · rw [mul_zero, Complex.ofReal_zero, zero_mul]
  rw [hdiag]
  unfold GamV GoffV tri
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  split_ifs with h
  · rw [add_zero]
    have hnR : (0:ℝ) < n := by exact_mod_cast (mem_S D hT hn).1
    have hmk : (m:ℝ) * k = n := by exact_mod_cast h
    have hx : (m:ℝ) * k / n = 1 := by rw [hmk, div_self hnR.ne']
    have hsq : Real.sqrt ((m:ℝ) * k * n) = n := by
      rw [hmk]; exact Real.sqrt_mul_self hnR.le
    rw [hx]
    unfold ccs cc
    rw [hsq]
    congr 2
    ring
  · rw [zero_add]

theorem far_sum (hD : D.h < 1 / 2) {T : ℝ} (hT : 2 ≤ T) :
    ∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)) ≤ 16 * T ^ (1/4 : ℝ) * T := by
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  set q := T ^ (1/4 : ℝ) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hT0 _
  have hq4 : q ^ 4 = T := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  have hq6 : q ^ 6 = Xtr T := by
    rw [hq, Xtr, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hSp : ∑ p ∈ D.S T, 1 / Real.sqrt p ≤ 2 * q := by
    have h1 : ∑ p ∈ D.S T, 1 / Real.sqrt p ≤ ∑ n ∈ Finset.Icc 1 ⌊ymol D.h T⌋₊, 1 / Real.sqrt n :=
      Finset.sum_le_sum_of_subset_of_nonneg (D.hS T hT) (fun _ _ _ => by positivity)
    refine h1.trans ((GammaAux.sum_inv_sqrt_floor_le (by unfold ymol; positivity)).trans ?_)
    have := GammaAux.sqrt_rpow_le hT1 hD.le
    unfold ymol; linarith
  have hSk : ∑ k ∈ Krange θ T, 1 / Real.sqrt k ≤ 2 * q := by
    refine (GammaAux.sum_inv_sqrt_floor_le (by unfold ymol; positivity)).trans ?_
    have := GammaAux.sqrt_rpow_le hT1 θ_lt.le
    unfold ymol; linarith
  have hSm : ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m ≤ 4 * q ^ 3 := by
    refine (GammaAux.sum_inv_sqrt_floor_le (by rw [← hq6]; positivity)).trans ?_
    have h2 : Real.sqrt (2 * Xtr T) ≤ 2 * q ^ 3 := by
      rw [Real.sqrt_le_left (by positivity), ← hq6]
      nlinarith [pow_nonneg hq0 6]
    linarith
  calc (∑ p ∈ D.S T, 1 / Real.sqrt p) * ((∑ k ∈ Krange θ T, 1 / Real.sqrt k)
          * ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m)
      ≤ (2 * q) * ((2 * q) * (4 * q ^ 3)) := by
        gcongr
    _ = 16 * q * q ^ 4 := by ring
    _ = 16 * q * T := by rw [hq4]

theorem near_sum {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) :
    ∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
      (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      ≤ 18 * M ^ 2 / T * (1 + Real.log (⌊ymol θ T⌋₊ : ℕ)) := by
  rw [Finset.sum_comm]
  have hk : ∀ k ∈ Krange θ T, ∑ p ∈ D.S T, ∑ m ∈ Mrange (Xtr T),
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
  exact (Finset.sum_le_sum hk).trans (ReflectedPackets.gamma_spacing_sum (D.S T) ⌊ymol θ T⌋₊ hM hT)

theorem term_le (w : Weight) {T W CG M : ℝ} (hT : 0 < T) (hW : 0 ≤ W) (hCG : 0 ≤ CG)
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
    have : |cc D T k m p| / s ≤ W / s := div_le_div_of_nonneg_right hcc hspos.le
    exact mul_le_mul this hG (norm_nonneg _) (div_nonneg hW hspos.le)
  refine h1.trans ?_
  have hind0 : 0 ≤ (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0) := by
    split_ifs <;> positivity
  have hWC : 0 ≤ W * CG := mul_nonneg hW hCG
  have hc1 : 1 ≤ 1 / Real.log 2 ^ 2 + 1 := by
    have : 0 ≤ 1 / Real.log 2 ^ 2 := by positivity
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

theorem norm_GoffV_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖GoffV D w T‖ ≤ C * T ^ (1/4 : ℝ) * Real.log T ^ 3 := by
  obtain ⟨CG, TG, hG⟩ := norm_Gam_near w
  obtain ⟨MP, hMP1, hMP⟩ := exists_MP
  obtain ⟨Mf, hMf1, hMf⟩ : ∃ Mf : ℝ, 1 ≤ Mf ∧ ∀ T : ℝ, 2 ≤ T → ∀ n, |D.v T n| ≤ Mf :=
    ⟨max D.M 1, le_max_right _ _, fun T hT n => (D.hM.2 T hT n).trans (le_max_left _ _)⟩
  obtain ⟨T₂, hT₂1, hT₂⟩ := kappa_lt_gap D hD w.kappa
  set CG' := max CG 0 with hCG'
  have hCG'0 : 0 ≤ CG' := le_max_right _ _
  set c₀ : ℝ := 1 / Real.log 2 ^ 2 + 1 with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  refine ⟨MP * Mf * CG' * 3 * (1152 + 16 * c₀), max TG (max T₂ 3), fun T hT => ?_⟩
  have hTG : T ≥ TG := le_trans (le_max_left _ _) hT
  have hTb : max T₂ 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT2' : T ≥ T₂ := le_trans (le_max_left _ _) hTb
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hTb
  have hT2 : 2 ≤ T := by linarith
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
  set M := 2 * T ^ D.h with hM
  have hM0 : 0 ≤ M := by positivity

  have hpt : ∀ p ∈ D.S T, ∀ k ∈ Krange θ T, ∀ m ∈ Mrange (Xtr T),
      ‖(if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖ ≤
      W * CG' * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      + W * CG' * c₀ / T * (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m))) := by
    intro p hp k hk m hm
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    obtain ⟨hp1, hpT⟩ := mem_S D hT2 hp
    have hind0 : 0 ≤ (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
        ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0) := by
      split_ifs <;> positivity
    by_cases hmk : m * k = p
    · rw [if_pos hmk, norm_zero]; positivity
    · rw [if_neg hmk]
      have hcc : |cc D T k m p| ≤ W := by
        unfold cc
        rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ _)]
        have hb := abs_b_le' (fun x hx => (hMP x hx).1) hT1 hk
        have hv := hMf T hT2 p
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
        have := GammaAux.kappa_lt_mul_log hT0 (by omega) hN (Ne.symm hmk) h1
        rwa [Nat.cast_mul] at this
      have hxpos : 0 < (m:ℝ) * k / p := by
        have : (0:ℝ) < m := by exact_mod_cast hm1
        have : (0:ℝ) < k := by exact_mod_cast hk1
        have : (0:ℝ) < p := by exact_mod_cast hp1
        positivity
      have hGb := hG T hTG _ hxpos hκ
      have hGb' : ‖Gam w T ((m:ℝ) * k / p)‖
          ≤ CG' * T / (1 + T ^ 2 * Real.log ((m:ℝ) * k / p) ^ 2) + CG' / T := by
        refine hGb.trans (add_le_add ?_ ?_)
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0.le)
            (by positivity)
        · exact div_le_div_of_nonneg_right (le_max_left _ _) hT0.le
      have hpM : 2 * (p:ℝ) ≤ M := by rw [hM]; linarith
      exact term_le D w hT0 hW0 hCG'0 hk1 hm1 (by omega) hpM hmk hcc hGb'

  have hnear := near_sum D hT0 hM0
  have hfar := far_sum D hD hT2
  have hM2 : M ^ 2 / T ≤ 4 := by
    have h1 : (T ^ D.h) ^ 2 ≤ T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
      calc T ^ (D.h * ((2:ℕ):ℝ)) ≤ T ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hT1.le (by push_cast; linarith)
        _ = T := Real.rpow_one T
    rw [div_le_iff₀ hT0, hM]; nlinarith
  have hlogK : 1 + Real.log (⌊ymol θ T⌋₊ : ℕ) ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos ⌊ymol θ T⌋₊ with h | h
    · rw [h]; simp; linarith
    · have hK : ((⌊ymol θ T⌋₊ : ℕ) : ℝ) ≤ T := by
        refine (Nat.floor_le (by unfold ymol; positivity)).trans ?_
        unfold ymol
        calc T ^ θ ≤ T ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hT1.le (θ_lt.le.trans (by norm_num))
          _ = T := Real.rpow_one T
      have := Real.log_le_log (by exact_mod_cast h) hK
      linarith
  have hlogK0 : 0 ≤ 1 + Real.log (⌊ymol θ T⌋₊ : ℕ) := by
    have := Real.log_natCast_nonneg ⌊ymol θ T⌋₊; linarith
  unfold GoffV tri
  calc ‖∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
          (if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖
      ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
          ‖(if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
          (W * CG' * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
            ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
          + W * CG' * c₀ / T * (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)))) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk =>
          Finset.sum_le_sum fun m hm => hpt p hp k hk m hm
    _ = W * CG' * 8 * (∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
          (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0))
        + W * CG' * c₀ / T * (∑ p ∈ D.S T, ∑ k ∈ Krange θ T, ∑ m ∈ Mrange (Xtr T),
          (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)))) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ W * CG' * 8 * (18 * M ^ 2 / T * (1 + Real.log (⌊ymol θ T⌋₊ : ℕ)))
        + W * CG' * c₀ / T * (16 * q * T) := by
        gcongr
    _ ≤ W * CG' * 8 * (18 * 4 * (2 * L)) + W * CG' * c₀ / T * (16 * q * T) := by
        have hfac : 18 * M ^ 2 / T * (1 + Real.log (⌊ymol θ T⌋₊ : ℕ)) ≤ 18 * 4 * (2 * L) := by
          calc 18 * M ^ 2 / T * (1 + Real.log (⌊ymol θ T⌋₊ : ℕ))
              = 18 * (M ^ 2 / T) * (1 + Real.log (⌊ymol θ T⌋₊ : ℕ)) := by ring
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

end ShortRed

end D9
end
end Src_D9_Short_Gamma

section Src_D9_Short_Poisson

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace D9
open LowBand BHB BHB.Red

namespace ShortRed

variable (D : GData)

theorem ReflV_eq (w : Weight) : ∃ T₀ : ℝ, ∀ T ≥ T₀, ReflV D w T = J0V D w T + JneV D w T := by
  obtain ⟨T₂, hT₂⟩ := Iterm1_eq_zero w
  refine ⟨max 2 T₂, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT1 : 1 ≤ T := by linarith
  have hTT₂ : T₂ ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  unfold ReflV J0V JneV tri pois
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp1 : 1 ≤ p := (mem_S D hT2 hp).1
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
    have hreal : bcoefP taper78 θ T k * dco (Xtr T) m * D.v T p / Real.sqrt ((m : ℝ) * k * p)
          * (Λ n / Real.sqrt n)
        = D.v T p * (bcoefP taper78 θ T k * (dco (Xtr T) m
          * (Λ n * (1 / Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)))))) := by
      rw [div_mul_div_comm, hsq]
      ring
    rw [hlog]
    unfold ccs cc
    calc _ = ((bcoefP taper78 θ T k * dco (Xtr T) m * D.v T p / Real.sqrt ((m : ℝ) * k * p)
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

theorem norm_J0V_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖J0V D w T‖ ≤ C * T ^ (1/2 + θ) * Real.log T ^ 2 := by
  obtain ⟨C₀, T₀, hC₀, h₀⟩ := PoissonAux.zero_mode_pos w
  obtain ⟨T₂, h₂⟩ := Iterm1_eq_zero w
  obtain ⟨Ck, hCk⟩ := sums_k'
  obtain ⟨Cp, Tp, hCp0, hTp2, hCp⟩ := sums_v D 1 one_pos
  refine ⟨C₀ * max Ck 0 * Cp, max (max 2 T₀) (max T₂ Tp), fun T hT => ?_⟩
  have hT2 : 2 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTT₀ : T₀ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTTp : Tp ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hθ1 : θ ≤ 1 := θ_lt.le.trans (by norm_num)
  have hs1 : D.h ≤ 1 := hD.le.trans (by norm_num)
  have hCk0 : 0 ≤ max Ck 0 := le_max_right _ _
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C₀ * T ^ (1/2 : ℝ) * Real.log T ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity

  have hpk : ∀ p ∈ D.S T, ∀ k ∈ Krange θ T,
      ‖∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ ≤ A / p := by
    intro p hp k hk
    obtain ⟨hp1, hpT⟩ := mem_S D hT2 hp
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

  have hks : ∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| ≤ max Ck 0 * T ^ θ :=
    (hCk T hT2).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _))
  have hp : ∀ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
      ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖
        ≤ |D.v T p| / p * (A * (max Ck 0 * T ^ θ)) := by
    intro p hp
    have hppos : (0:ℝ) < p := by exact_mod_cast (mem_S D hT2 hp).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hk : ‖∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖
        ≤ (∑ k ∈ Krange θ T, |bcoefP taper78 θ T k|) * (A / p) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hpk p hp k hk) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_right hks (by positivity)))
      (abs_nonneg _)).trans_eq ?_
    ring
  unfold J0V pois
  beta_reduce
  calc _ ≤ ∑ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, |D.v T p| / p * (A * (max Ck 0 * T ^ θ)) := Finset.sum_le_sum hp
    _ = (∑ p ∈ D.S T, |D.v T p| / p) * (A * (max Ck 0 * T ^ θ)) := by rw [Finset.sum_mul]
    _ ≤ Cp * (A * (max Ck 0 * T ^ θ)) :=
        mul_le_mul_of_nonneg_right (hCp T hTTp).1 (by positivity)
    _ = C₀ * max Ck 0 * Cp * T ^ (1/2 + θ) * Real.log T ^ 2 := by
        rw [hA, Real.rpow_add hT0]
        ring

theorem norm_JneV_sub_LsumV_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖JneV D w T - LsumV D w T‖ ≤ C * T ^ (7/8 + θ/4) * Real.log T ^ 2 := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 / 2 - θ) / 2 := ⟨_, rfl⟩
  have hθ0 := θ_pos
  have hθ1 := θ_lt
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 / 2 := by rw [hε]; linarith
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := PoissonAux.linearization_pos w hε0 hε1
  obtain ⟨T₂, h₂⟩ := Iterm1_eq_zero w
  obtain ⟨Ck, hCk⟩ := sums_k'
  obtain ⟨Cp, Tp, hCp0, hTp2, hCp⟩ := sums_v D ε hε0
  refine ⟨4 * C₁ * max Ck 0 * Cp, max (max 4 T₁) (max T₂ Tp), fun T hT => ?_⟩
  have hT4 : 4 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTT₁ : T₁ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTTp : Tp ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT2 : 2 ≤ T := by linarith
  have hCk0 : 0 ≤ max Ck 0 := le_max_right _ _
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
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ,
      Q = C₁ * T ^ (θ * ε) * T ^ (1/2 + ε) * (1 + Real.log T) * (2 * Real.log T) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity

  have hpk : ∀ p ∈ D.S T, ∀ k ∈ Krange θ T,
      ‖(∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k (n * p) j‖
        ≤ Q * (p : ℝ) ^ (-(1 + ε)) := by
    intro p hp k hk
    obtain ⟨hp1, hpT⟩ := mem_S D hT2 hp
    have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
    have hkθ : (k : ℝ) ≤ T ^ θ := le_of_mem_Krange hT0.le hk
    have hkT : (k : ℝ) ≤ T :=
      hkθ.trans (PoissonAux.rpow_le_self' hT1 (θ_lt.le.trans (by norm_num)))
    have hpT' : (p : ℝ) ≤ T := hpT.trans (PoissonAux.rpow_le_self' hT1 (hD.le.trans (by norm_num)))
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hp_half : (p : ℝ) ≤ T ^ (1/2 : ℝ) :=
      hpT.trans (Real.rpow_le_rpow_of_exponent_le hT1 hD.le)
    have hS : 2 ≤ (k : ℝ) * T / p := by
      rw [le_div_iff₀ hppos]
      nlinarith [mul_le_mul_of_nonneg_right hsq2 (by positivity : (0:ℝ) ≤ T ^ (1/2 : ℝ)),
        mul_le_mul_of_nonneg_right hk1' hT0.le,
        (show T ^ (1/2 : ℝ) * T ^ (1/2 : ℝ) = T by rw [← Real.rpow_add hT0]; norm_num)]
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
    have hkε : (k:ℝ) ^ ε ≤ T ^ (θ * ε) := by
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
      _ ≤ C₁ * T ^ (θ * ε) * T ^ (1/2 + ε) * (1 + Real.log T) * (2 * Real.log T)
          * (p:ℝ) ^ (-(1 + ε)) := by
          rw [hTT]
          gcongr
      _ = Q * (p:ℝ) ^ (-(1 + ε)) := by rw [hQ]

  have hks : ∑ k ∈ Krange θ T, |bcoefP taper78 θ T k| ≤ max Ck 0 * T ^ θ :=
    (hCk T hT2).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _))
  have hp : ∀ p ∈ D.S T,
      ‖(D.v T p : ℂ) * ∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (D.v T p : ℂ) * ∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)‖
        ≤ |D.v T p| * (p:ℝ) ^ (-(1 + ε)) * (Q * (max Ck 0 * T ^ θ)) := by
    intro p hp
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hk : ‖∑ k ∈ Krange θ T, ((bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j))‖
        ≤ (∑ k ∈ Krange θ T, |bcoefP taper78 θ T k|) * (Q * (p:ℝ) ^ (-(1 + ε))) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hpk p hp k hk) (abs_nonneg _)
    have hpe : 0 ≤ (p:ℝ) ^ (-(1 + ε)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    refine (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_right hks (by positivity)))
      (abs_nonneg _)).trans_eq ?_
    ring
  have hexp : θ * ε + (1/2 + ε) + θ ≤ 7/8 + θ/4 := by
    rw [hε]; nlinarith [sq_nonneg (θ - 1/2)]
  have hTe : T ^ (θ * ε) * T ^ (1/2 + ε) * T ^ θ ≤ T ^ (7/8 + θ/4) := by
    rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT1 hexp
  have hLL : (1 + Real.log T) * (2 * Real.log T) ≤ 4 * Real.log T ^ 2 := by nlinarith
  unfold JneV LsumV pois
  beta_reduce
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (D.v T p : ℂ) * ∑ k ∈ Krange θ T, (bcoefP taper78 θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1 + ε)) * (Q * (max Ck 0 * T ^ θ)) :=
        Finset.sum_le_sum hp
    _ = (∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1 + ε))) * (Q * (max Ck 0 * T ^ θ)) := by
        rw [Finset.sum_mul]
    _ ≤ Cp * (Q * (max Ck 0 * T ^ θ)) :=
        mul_le_mul_of_nonneg_right (hCp T hTTp).2.1 (by positivity)
    _ = (C₁ * max Ck 0 * Cp) * (T ^ (θ * ε) * T ^ (1/2 + ε) * T ^ θ)
          * ((1 + Real.log T) * (2 * Real.log T)) := by
        rw [hQ]; ring
    _ ≤ (C₁ * max Ck 0 * Cp) * T ^ (7/8 + θ/4) * (4 * Real.log T ^ 2) := by
        gcongr
    _ = 4 * C₁ * max Ck 0 * Cp * T ^ (7/8 + θ/4) * Real.log T ^ 2 := by ring

theorem LsumV_eq_LinVp (w : Weight) {T : ℝ} (hT : 2 ≤ T) : LsumV D w T = D.LinVp w T := by
  have hT0 : 0 < T := by linarith
  unfold LsumV GData.LinVp pois
  beta_reduce
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp1 : 1 ≤ p := (mem_S D hT hp).1
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hc0 : (fun n : ℕ => ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)) 0 = 0 := by simp
  have h1 : ∑' M : ℕ, (acoefV k p M : ℂ) * wtwo w.h T ((M : ℝ) * p / k)
      = ∑' n : ℕ, ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) * p / k) := by
    rw [← tsum_divisors_mul (c := fun n : ℕ => ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ))
      (W := fun M : ℕ => wtwo w.h T ((M : ℝ) * p / k)) hc0 (PoissonAux.summable_double w hT0 hk1 hp1)]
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
      rw [(tsum_Lterm1 w hT0 hk1 hnp1).2]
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

end ShortRed

end D9
end
end Src_D9_Short_Poisson
