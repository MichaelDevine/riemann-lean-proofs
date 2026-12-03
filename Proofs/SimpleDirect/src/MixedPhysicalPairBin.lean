/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Full physical reflected kernel for an unmarked derivative against two
   ordinary prime letters, for all valid ordered pairs. -/
import MixedPairDilation
import MixedFreeRadialPower

noncomputable section
open MeasureTheory Filter Topology Distinct67 Polynomial Distinct67.WPD.MMAux
open scoped BigOperators
namespace FortyBoxPhysicalWords
open FortyBoxMarked.Mixed

def Dblock (j : ℕ) (θ s v v2 : ℝ) : ℝ :=
  Pc (X^j) θ s * (1/2-v+v^2/2-v2) +
    (1-v)*θ/((j:ℝ)+1)*Pc (X^(j+1)) θ s

def Dpair (j : ℕ) (θ x y : ℝ) : ℝ :=
  Dblock j θ 0 (x+y) (x^2+y^2) - Dblock j θ x y (y^2) -
    Dblock j θ y x (x^2) + Dblock j θ (x+y) 0 0

theorem Dpair_cont (j : ℕ) (θ : ℝ) : Continuous (fun z : ℝ×ℝ => Dpair j θ z.1 z.2) := by
  have H (i : ℕ) := Pc_continuous (X^i) θ
  unfold Dpair Dblock
  fun_prop

theorem Dpair_comm (j : ℕ) (θ x y : ℝ) : Dpair j θ x y = Dpair j θ y x := by
  unfold Dpair
  rw [add_comm x y,add_comm (x^2) (y^2)]; ring

theorem monomial_tail_pc (j : ℕ) {θ s : ℝ} (hθ : 0<θ) (hs : 0 ≤ s) :
    (∫ t in Set.Ioi s, Ptilde (X^j) θ t) =
      θ/((j:ℝ)+1)*Pc (X^(j+1)) θ s := by
  rw [monomial_tail j hθ hs, ← Pc_eq (P:=X^(j+1)) (by simp) hθ hs]
  by_cases h : s≤θ <;> simp [Ptilde,h,hs] <;> ring

theorem Dd_pair (n : ℕ) {θ x y : ℝ} (hθ : 0<θ) (hx : 0≤x) (hy : 0≤y) :
    Dd (X^(n+1)) θ 2 (Fin.cons x (Fin.cons (α:=fun _ : Fin 1 => ℝ) y finZeroElim)) = Dpair (n+1) θ x y := by
  let v : Fin 2 → ℝ := Fin.cons x (Fin.cons (α:=fun _ : Fin 1 => ℝ) y finZeroElim)
  have vpos (i : Fin 2) : 0≤v i := by fin_cases i <;> first | exact hx | exact hy
  have Spos (s : Finset (Fin 2)) := Finset.sum_nonneg (s:=s) (fun i _ => vpos i)
  have eq (s : Finset (Fin 2)) :
      Ptilde (X^(n+1)) θ (∑ i ∈ s,v i)*(1/2-∑ i ∈ sᶜ,v i+(∑ i ∈ sᶜ,v i)^2/2-∑ i ∈ sᶜ,(v i)^2) +
        (1-∑ i ∈ sᶜ,v i)*(∫ t in Set.Ioi (∑ i ∈ s,v i),Ptilde (X^(n+1)) θ t) =
        Dblock (n+1) θ (∑ i ∈ s,v i) (∑ i ∈ sᶜ,v i) (∑ i ∈ sᶜ,(v i)^2) := by
    rw [Pc_eq (by simp) hθ (Spos s),monomial_tail_pc _ hθ (Spos s)]
    unfold Dblock; ring
  change Dd (X^(n+1)) θ 2 v = _
  unfold Dd
  simp_rw [eq]
  have enum : (Finset.univ:Finset (Finset (Fin 2))) = {∅,{0},{1},Finset.univ} := by decide
  have hc0 : ({0}:Finset (Fin 2))ᶜ = {1} := by decide
  have hc1 : ({1}:Finset (Fin 2))ᶜ = {0} := by decide
  have h0 : (∅:Finset (Fin 2)) ∉ ({{0},{1},Finset.univ}:Finset (Finset (Fin 2))) := by decide
  have h1 : ({0}:Finset (Fin 2)) ∉ ({{1},Finset.univ}:Finset (Finset (Fin 2))) := by decide
  have h2 : ({1}:Finset (Fin 2)) ∉ ({Finset.univ}:Finset (Finset (Fin 2))) := by decide
  rw [enum]
  simp only [Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_singleton,hc0,hc1,
    Finset.compl_empty,Finset.compl_univ,Finset.card_empty,Finset.card_singleton,Finset.card_univ,
    Fintype.card_fin,Fin.sum_univ_two,Finset.sum_empty,v,Dpair]
  simp <;> ring

theorem delta_pair (a b n : ℕ) {ψ θ : ℝ} (hψ : 0<ψ) (hθ : 0<θ) :
    Delta (X^(n+1)) θ ψ (word (.two a b)).kern =
      ∫ x in left a..right a, affine a x * ∫ y in left b..right b, affine b y*Dpair (n+1) θ (ψ*x) (ψ*y) := by
  let G := fun z : ℝ×ℝ => Dpair (n+1) θ z.1 z.2
  let F (a b : ℕ) := fun z : ℝ×ℝ => scaled ψ a z.1*scaled ψ b z.2*G z
  have intF (a b : ℕ) : Integrable (F a b) := scaledIntegrable hψ a b (Dpair_cont _ _)
  have swap : (∫ z : ℝ×ℝ,F b a z) = ∫ z : ℝ×ℝ,F a b z := by
    have H := integral_prod_swap (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ)) (F a b)
    change (∫ z : ℝ×ℝ,F a b z.swap) = ∫ z : ℝ×ℝ,F a b z at H
    rw [← H]
    congr 1; funext z; dsimp [F,G]; rw [Dpair_comm _ _ z.1 z.2]; ring
  rw [pair_kernel,Delta,tsum_eq_single 2]
  · simp only [Kern.dilate,WPB.WK.single_f_self]
    rw [← integral_indicator measurableSet_Ici,integral_fin2]
    have integrands : ∀ z : ℝ×ℝ,
        (Set.Ici (0:Fin 2 → ℝ)).indicator (fun v => ψ⁻¹^2 * pairTaper a b (fun i => v i/ψ) *
          Dd (X^(n+1)) θ 2 v) (Fin.cons z.1 (Fin.cons (α:=fun _ : Fin 1 => ℝ) z.2 finZeroElim)) =
        F a b z+F b a z := by
      rintro ⟨x,y⟩
      let v : Fin 2 → ℝ := Fin.cons x (Fin.cons (α:=fun _ : Fin 1 => ℝ) y finZeroElim)
      have inS : v ∈ Set.Ici 0 ↔ 0≤x ∧ 0≤y := by
        constructor
        · intro h; exact ⟨h 0,h 1⟩
        · intro h i; fin_cases i <;> first | exact h.1 | exact h.2
      by_cases h : 0≤x ∧ 0≤y
      · rw [Set.indicator_of_mem (inS.mpr h)]
        dsimp [v,F,G,scaled,pairTaper]
        rw [Dd_pair n hθ h.1 h.2]
        simp <;> ring
      · rw [Set.indicator_of_notMem (fun k=>h (inS.mp k))]
        have negative (a : ℕ) (x : ℝ) (hx : ¬0≤x) : scaled ψ a x=0 := by
          by_contra hn; exact hx ((mul_nonneg hψ.le (by unfold left; positivity)).trans ((scaled_support hψ a _ hn).1))
        rcases not_and_or.mp h with h|h <;> simp [F,negative _ _ h]
    simp_rw [integrands]
    rw [integral_add (intF a b) (intF b a),swap]
    have dil := double_dilation hψ a b (Dpair_cont (n+1) θ)
    change (∫ z : ℝ×ℝ,F a b z) = _ at dil
    rw [dil]; norm_num [Nat.factorial] <;> ring
  · intro d hd
    simp [Kern.dilate,WPB.WK.single_f_ne _ hd]

theorem physical_pair (rh : RiemannHypothesis) (wt : BHB.Weight) (a b n : ℕ)
    (hw : M40Ordinary.Word.two a b ∈ M40Ordinary.words) :
    MomentLimit wt.toHeightWeight (fun T z => (detector (X^(n+1)) (M40Mixed.θ:ℝ) T z *
      star ((word (.two a b)).eval (M40Ordinary.psi:ℝ) T z)).re)
      (∫ x in left a..right a, affine a x * ∫ y in left b..right b, affine b y *
        Dpair (n+1) (M40Mixed.θ:ℝ) ((M40Ordinary.psi:ℝ)*x) ((M40Ordinary.psi:ℝ)*y)) := by
  rw [← delta_pair _ _ _ (by norm_num [M40Ordinary.psi]) (by norm_num [M40Mixed.θ,M40Ordinary.psi])]
  exact unmarked_native rh wt n _ hw

#print axioms physical_pair
end FortyBoxPhysicalWords
end
