/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramMellinFinite
import GramMellinPhysical
import GramPhysicalMarks

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram
open FortyBoxMarked

def MarkIdx : Label → Type
  | .empty => Unit
  | .one _ => ℕ
  | .two _ _ => ℕ × ℕ
def markSet : (l : Label) → ℕ → Finset (MarkIdx l)
  | .empty,_ => {()}
  | .one _,N => primeBox N
  | .two _ _,N => primeBox N ×ˢ primeBox N
def markProduct : (l : Label) → MarkIdx l → ℕ
  | .empty,_ => 1
  | .one _,p => p
  | .two _ _,p => p.1.lcm p.2
def markWt : (l : Label) → ℝ → MarkIdx l → ℝ
  | .empty,_,_ => 1
  | .one r,L,p => (xp L p)^(r+1)
  | .two r s,L,z => if z.1=z.2 then 0 else (xp L z.1)^(r+1)*(xp L z.2)^(s+1)

private theorem primeBox_prime {p N : ℕ} (hp : p ∈ primeBox N) : p.Prime :=
  (Finset.mem_filter.mp hp).2

theorem markProduct_sq (l : Label) (N : ℕ) : ∀ i ∈ markSet l N, Squarefree (markProduct l i) := by
  classical
  cases l with
  | empty => simp [markProduct]
  | one r =>
    change ∀ p ∈ primeBox N, Squarefree p
    intro p hp
    exact (primeBox_prime hp).squarefree
  | two r s =>
    rintro ⟨p,q⟩ hpq
    have h := Finset.mem_product.mp hpq
    have hp : p.Prime := primeBox_prime h.1
    have hq : q.Prime := primeBox_prime h.2
    change Squarefree (p.lcm q)
    by_cases he : p=q
    · subst q; simpa using hp.squarefree
    · have hs := Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp hq).mpr he,hp.squarefree,hq.squarefree⟩
      exact hs.squarefree_of_dvd (Nat.lcm_dvd_iff.mpr ⟨dvd_mul_right _ _,dvd_mul_left _ _⟩)

theorem marks_exact (l : Label) (L : ℝ) {k N : ℕ} (hk : 0 < k) (hN : k ≤ N) :
    divisorMark (markSet l N) (markProduct l) (markWt l L) k = l.weight L k := by
  cases l with
  | empty => simp [markSet,divisorMark,markProduct,markWt,Label.weight] <;> exact Finset.card_singleton ()
  | one r => exact single_divisorMark hk hN L r
  | two r s => exact pair_divisorMark hk hN L r s

theorem true_taper (l : Label) (j : ℕ) {θ T : ℝ} (hθ : 0<θ) (ht : θ≤1) (hT : 1<T)
    {k : ℕ} (hk : k ∈ BHB.Krange θ T) :
    (FortyBoxMellin.marked l j θ).taper (BHB.ymol θ T) k =
      (Real.log (BHB.ymol θ T/k)/Real.log (BHB.ymol θ T))^j * l.weight (Real.log T) k := by
  have hlog : Real.log (BHB.ymol θ T)/θ = Real.log T := by
    rw [BHB.ymol,Real.log_rpow (by linarith : 0<T)]
    field_simp [hθ.ne']
  have hb : |(μ k : ℝ)*FortyBoxMellin.rawMark l j θ (BHB.ymol θ T) k| ≤ 1 := by
    simpa only [FortyBoxMellin.rawMark,monomialCoeff,hlog,mul_assoc] using
      abs_monomialCoeff_le_one l j hθ ht hT hk
  change (if |(μ k:ℝ)*FortyBoxMellin.rawMark l j θ (BHB.ymol θ T) k| ≤ 1
    then FortyBoxMellin.rawMark l j θ (BHB.ymol θ T) k else 0) = _
  rw [if_pos hb]
  simp only [FortyBoxMellin.rawMark,hlog]

theorem physical_tuple_identity (l : Label) (j : ℕ) {θ T : ℝ} (hθ : 0<θ) (ht : θ≤1) (hT : 1<T)
    {n : ℕ} (hn : 0<n) :
    let y := BHB.ymol θ T
    ∀ a ∈ (Finset.Icc 1 ⌊y/n⌋₊).filter (fun a => Nat.Coprime a n),
      ((FortyBoxMellin.marked l j θ).taper y (n*a) : ℂ) =
        ((FortyBoxMellin.marked .empty j θ).taper y (n*a) : ℂ) *
          ∑ i ∈ markSet l ⌊y⌋₊, if markProduct l i ∣ n*a then (markWt l (Real.log T) i : ℂ) else 0 := by
  intro y a ha
  obtain ⟨ha1,haN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  rw [Nat.floor_div_natCast] at haN
  have hk : n*a ∈ BHB.Krange θ T := Finset.mem_Icc.mpr ⟨Nat.mul_pos hn ha1,
    (Nat.mul_le_mul_left n haN).trans (Nat.mul_div_le _ _)⟩
  have hv := marks_exact l (Real.log T) (Nat.mul_pos hn ha1) (Finset.mem_Icc.mp hk).2
  have hc : (∑ i ∈ markSet l ⌊y⌋₊, if markProduct l i ∣ n*a then (markWt l (Real.log T) i:ℂ) else 0) =
      (l.weight (Real.log T) (n*a):ℂ) := by
    rw [← hv]
    unfold divisorMark
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : markProduct l i ∣ n*a <;> simp [he]
  rw [hc]
  dsimp only [y]
  rw [true_taper l j hθ ht hT hk,true_taper .empty j hθ ht hT hk]
  simp [Label.weight,Complex.ofReal_mul]

/-- The two functions required by the transported SS_diag, with the
physical internal marks and no hypothesis on arithmetic asymptotics. -/
theorem physical_transfers (l : Label) (j : ℕ) {θ T : ℝ} (hθ : 0<θ) (ht : θ≤1) (hT : 1<T)
    {n : ℕ} (hn : 0<n) (e α ν β w : ℂ) :
    let y := BHB.ymol θ T
    let g := FortyBoxMellin.marked l j θ
    let g₀ := FortyBoxMellin.marked .empty j θ
    let J := markSet l ⌊y⌋₊
    let R := fun i => freshPart (markProduct l i) n
    let u := fun i => (markWt l (Real.log T) i:ℂ)
    FortyBoxMellin.BHB.MTP.AAn g y (e+w) n =
      ∑ i ∈ J, u i*(((μ (R i):ℂ)*aWeight (e+w) (R i))*
        FortyBoxMellin.BHB.MTP.AAn g₀ y (e+w) (n*R i)) ∧
    FortyBoxMellin.BHB.MTP.QQn g y e α ν β w n =
      ∑ i ∈ J, u i*(((μ (R i):ℂ)*qWeight (BHB.MTP.taup e α ν β w) (R i))*
        FortyBoxMellin.BHB.MTP.QQn g₀ y e α ν β w (n*R i)) := by
  have hW := physical_tuple_identity l j hθ ht hT hn
  have hs := markProduct_sq l ⌊BHB.ymol θ T⌋₊
  exact ⟨aam_mark_transfer _ _ _ hs _ _ _ _ hW _,qqn_mark_transfer _ _ _ hs _ _ _ _ hW _ _ _ _ _⟩

end FortyBoxGram
end
