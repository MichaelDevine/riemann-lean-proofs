/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Four-letter words: their kernel, the uniform variation of one moving coordinate of the
   symmetrized quartic kernel, and the RH-only mixed zero mean against every valid one- and
   two-prime labelled monomial detector. Degree-four companion of `FrontierCubicBV` and
   `FrontierMarkedTrace`. Every statement is for an arbitrary word with `valid q = true`
   (letters below 20, cost at most 10) and at most four letters; no word list is used. -/
import FrontierMarkedTrace
import FrontierQuarticKernels
noncomputable section
open MeasureTheory Filter Topology Distinct67 Polynomial
open scoped BigOperators
namespace FrontierWords
open FortyBoxPhysicalWords (variationBound)

theorem kernel_four (a b c d:ℕ) :
    (word [a,b,c,d]).kern=
      Kern.single 4 (FrontierMarked.quad (taper a) (taper b) (taper c) (taper d)) := by
  rw [show word [a,b,c,d]=letter a ::ₘ word [b,c,d] from rfl,WPB.WK.word_kern_cons,kernel_three]
  exact FrontierMarked.one_three (taper a) _

/-- The three spectator letters of a four-letter word, at three fixed coordinates. -/
def spectator3 (a b c:ℕ) (r s t:ℝ) : ℝ :=
  taper a r*(taper b s*taper c t+taper b t*taper c s)+
  taper a s*(taper b r*taper c t+taper b t*taper c r)+
  taper a t*(taper b r*taper c s+taper b s*taper c r)

theorem spectator3_abs (a b c:ℕ) (r s t:ℝ) :
    |spectator3 a b c r s t|≤6*(taperSup a*taperSup b*taperSup c) := by
  have p (x y z:ℝ) : |taper a x*taper b y*taper c z|≤taperSup a*taperSup b*taperSup c := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (sup_bound a _) (sup_bound b _) (abs_nonneg _) (sup_nonneg a))
      (sup_bound c _) (abs_nonneg _) (mul_nonneg (sup_nonneg a) (sup_nonneg b))
  have e : spectator3 a b c r s t=taper a r*taper b s*taper c t+taper a r*taper b t*taper c s+
      taper a s*taper b r*taper c t+taper a s*taper b t*taper c r+
      taper a t*taper b r*taper c s+taper a t*taper b s*taper c r := by
    unfold spectator3; ring
  have h1:=abs_le.mp (p r s t)
  have h2:=abs_le.mp (p r t s)
  have h3:=abs_le.mp (p s r t)
  have h4:=abs_le.mp (p s t r)
  have h5:=abs_le.mp (p t r s)
  have h6:=abs_le.mp (p t s r)
  rw [e,abs_le]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2]

/-- The quartic kernel by the letter that takes the first coordinate. -/
theorem quad_first (a b c d:ℕ) (x:Fin 4→ℝ) :
    FrontierMarked.quad (taper a) (taper b) (taper c) (taper d) x=
      spectator3 b c d (x 1) (x 2) (x 3)*taper a (x 0)+spectator3 a c d (x 1) (x 2) (x 3)*taper b (x 0)+
      spectator3 a b d (x 1) (x 2) (x 3)*taper c (x 0)+spectator3 a b c (x 1) (x 2) (x 3)*taper d (x 0) := by
  simp [FrontierMarked.quad,FrontierMarked.triple,spectator3]
  ring

theorem quadSlice {ψ:ℝ} (hψ:0<ψ) (a b c d:ℕ) :
    ∃ L : ℝ, 0≤L ∧ ∀ v : Fin 3→ℝ,
      eVariationOn (fun t=>((word [a,b,c,d]).kern.dilate ψ).f 4 (Fin.cons t v)) (Set.Ici 0)≤ENNReal.ofReal L := by
  let B (x y z w:ℕ):=6*(taperSup y*taperSup z*taperSup w)*taperBudget x
  have hn (x y z w:ℕ):0≤B x y z w :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (sup_nonneg y) (sup_nonneg z)) (sup_nonneg w)))
      (budget_pos x)
  let L:=|ψ⁻¹^4| *(B a b c d+B b a c d+B c a b d+B d a b c)
  refine ⟨L,mul_nonneg (abs_nonneg _)
    (add_nonneg (add_nonneg (add_nonneg (hn _ _ _ _) (hn _ _ _ _)) (hn _ _ _ _)) (hn _ _ _ _)),?_⟩
  intro v
  let p:=v 0/ψ
  let q:=v 1/ψ
  let r:=v 2/ψ
  have mono : Monotone (fun t : ℝ=>t/ψ) := fun x y h=>div_le_div_of_nonneg_right h hψ.le
  have hv (x y z w:ℕ) :
      variationBound (fun t=>spectator3 y z w p q r*taper x (t/ψ)) (B x y z w) := by
    exact (((taperVariation x).comp_mono mono).scale (spectator3 y z w p q r)).mono
      (mul_le_mul_of_nonneg_right (spectator3_abs y z w _ _ _) (budget_pos x))
  have hsum:=((((hv a b c d).add (hv b a c d)).add (hv c a b d)).add (hv d a b c)).scale (ψ⁻¹^4)
  convert hsum.toVariation using 2
  funext t
  rw [kernel_four]
  have hv1 : Fin.cons (α:=fun _ : Fin 4=>ℝ) t v (1:Fin 4) = v 0 := rfl
  have hv2 : Fin.cons (α:=fun _ : Fin 4=>ℝ) t v (2:Fin 4) = v 1 := rfl
  have hv3 : Fin.cons (α:=fun _ : Fin 4=>ℝ) t v (3:Fin 4) = v 2 := rfl
  have hv0 : Fin.cons (α:=fun _ : Fin 4=>ℝ) t v (0:Fin 4) = t := rfl
  simp only [Kern.dilate,WPB.WK.single_f_self,quad_first,hv0,hv1,hv2,hv3,p,q,r]

/-- Slice variation for every word of at most four letters. -/
theorem genuineSlice4 {ψ : ℝ} (hψ : 0<ψ) (q : List ℕ) (hq : q.length≤4) (e : ℕ) :
    ∃ L : ℝ, 0≤L ∧ ∀ v : Fin e → ℝ,
      eVariationOn (fun t => ((word q).kern.dilate ψ).f (e+1) (Fin.cons t v)) (Set.Ici 0) ≤ ENNReal.ofReal L := by
  by_cases h3 : q.length≤3
  · exact genuineSlice hψ q h3 e
  · have h4 : q.length=4 := by omega
    obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d,q=[a,b,c,d] := by
      rcases q with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨x,rest⟩⟩⟩⟩⟩
      · simp at h4
      · simp at h4
      · simp at h4
      · simp at h4
      · exact ⟨a,b,c,d,rfl⟩
      · simp at h4
    by_cases h:e=3
    · subst e; exact quadSlice hψ a b c d
    · rw [kernel_four]
      apply FortyBoxPhysicalWords.zeroVar
      intro u; simp [Kern.dilate,WPB.WK.single_f_ne _ (by omega : e+1≠4)]

/-- A valid word is regular and has length at most one, whatever list it is drawn from. -/
theorem admissible_valid {w:List ℕ} (h:valid w=true) : (word w).Regular ∧ (word w).len≤1 := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨regular_word _ h.1,?_⟩
  rw [word_len]
  have hcost : (cost w:ℝ)≤10 := by exact_mod_cast h.2
  linarith

theorem nativeCond4 {ψ : ℝ} (hψ : 0<ψ) (hs : ψ<1) {q : List ℕ}
    (hv : valid q=true) (hq : q.length≤4) (d : ℕ) : ∃ R M,
    ∀ᶠ T : ℝ in atTop, WPD.CondN ψ R M T (WPD.kernCoef d (((word q).kern.dilate ψ).f d) T) := by
  obtain ⟨reg,len⟩ := admissible_valid hv
  let K := ((word q).kern.dilate ψ).f d
  cases d with
  | zero => exact ⟨0,|K 0|,(eventually_gt_atTop (1:ℝ)).mono fun T hT =>
      WPD.DeltaAux.condN_const _ hψ hT⟩
  | succ e =>
    have hk := WPB.word_kern_dilate_regular ψ hψ _ reg
    obtain ⟨B,hB⟩ := (hk.reg (e+1)).bdd
    obtain ⟨L,hL,hvar⟩ := genuineSlice4 hψ q hq e
    refine ⟨e+1,B+L,(eventually_gt_atTop (1:ℝ)).mono fun T hT => ?_⟩
    apply WPD.XuAux.condN_of_sliceVariation (hk.reg _) (hk.symm _) hs _ hB hL hvar hT
    intro u hu
    have bound := WPB.word_kern_lenLE ψ hψ _ reg _ u hu
    nlinarith

open FortyBoxMarked FortyBoxMarked.Mixed FortyBoxGram.Physical

/-- RH-only mixed zero mean of a valid labelled monomial detector against any valid word of at
most four letters. Same conclusion as `actual_mixed`, without the 318-word list. -/
theorem actual_mixed4 (rh : RiemannHypothesis) (wt : BHB.Weight) (l : Label) (hl : ValidLabel l)
    (j : ℕ) {q : List ℕ} (hv : valid q=true) (hq : q.length≤4) :
    MomentLimit wt.toHeightWeight (fun T z=>(physicalDetector l (X^(j+1)) (psi/2:ℚ) T z*
      star ((word q).eval (psi:ℝ) T z)).re)
      (∑ d ∈ Finset.range ((word q |> WPB.wordDeg)+1),
        labelIntegral l (X^(j+1)) (psi/2:ℚ) d (((word q).kern.dilate (psi:ℝ)).f d)) := by
  have hp : (0:ℝ)<(psi:ℝ) := by norm_num [psi]
  have h1 : (psi:ℝ)<1 := by norm_num [psi]
  have ht : (0:ℚ)<psi/2 := by norm_num [psi]
  have hh : (psi/2:ℚ)<1/2 := by norm_num [psi]
  have hG := physical_native_gram rh l l hl hl j j wt ht hh
  have a := admissible_valid hv
  exact physicalWord rh wt l (X^(j+1)) (by simp) _ a.1 a.2 (by exact_mod_cast ht)
    (by norm_num [psi]) hp h1 hG (fun d _=>nativeCond4 hp h1 hv hq d)

#print axioms kernel_four
#print axioms genuineSlice4
#print axioms actual_mixed4
end FrontierWords
end
