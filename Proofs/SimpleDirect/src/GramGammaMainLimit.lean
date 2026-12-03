/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramGammaScaling
import GramGammaReduction
open MeasureTheory Filter Topology Complex BHB BHB.M2 BHB.MTP
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace FortyBoxGram.Physical
open FortyBoxMarked Native

def basePair (g h : FortyBoxMellin.Family) (y : ℝ) (k t : ℕ) : ℂ :=
  (((μ k:ℝ)*g.taper y k*((μ t:ℝ)*h.taper y t):ℝ):ℂ)*(((k.gcd t:ℕ):ℂ)/((k:ℂ)*(t:ℂ)))

def predPair (g h : FortyBoxMellin.Family) (wt : Weight) (θ T : ℝ) : ℂ :=
  ∑ k ∈ Krange θ T, ∑ t ∈ Krange θ T, basePair g h (ymol θ T) k t*
    (Jint wt T (aOf k t) (qOf k t):ℂ)

theorem predPair_self (g : FortyBoxMellin.Family) (wt : Weight) (θ T : ℝ) :
    predPair g g wt θ T=(FortyBoxTrace.BHB.M2.M2pred g.toTrace wt θ T:ℂ) := by
  unfold predPair basePair FortyBoxTrace.BHB.M2.M2pred
  push_cast
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => by
    dsimp only [FortyBoxTrace.BHB.bcoef,FortyBoxMellin.Family.toTrace]; push_cast; ring

private theorem sum_list_pair (s : Finset ℕ) (v : List BrMon) (F : BrMon → ℕ → ℕ → ℂ) :
    (∑ k ∈ s, ∑ t ∈ s, (v.map (fun d => F d k t)).sum) =
    (v.map (fun d => ∑ k ∈ s, ∑ t ∈ s, F d k t)).sum := by
  induction v with
  | nil => simp
  | cons d vs ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

theorem pred_gamma_finite (l r : Label) (i j : ℕ) (wt : Weight) {θ T : ℝ} (ht : 1<T) :
    predPair (FortyBoxMellin.marked l (i+1) θ) (FortyBoxMellin.marked r (j+1) θ) wt θ T /
      ((T:ℂ)*(Real.log T:ℂ)^3) =
    (brList.map (fun d => brFactor wt d T * gammaCoeff l r i j d.m d.n θ T)).sum := by
  let g := FortyBoxMellin.marked l (i+1) θ
  let h := FortyBoxMellin.marked r (j+1) θ
  let L := Real.log T
  let den := (T:ℂ)*(L:ℂ)^3
  let y := ymol θ T
  let s := Krange θ T
  let E := fun (d : BrMon) (k t : ℕ) => gammaMass g h y L k t *
    ((-gammaX L k t)^d.m/(d.m ! : ℂ))*((-gammaY L k t)^d.n/(d.n ! : ℂ))
  let F := fun (d : BrMon) (k t : ℕ) => brFactor wt d T*E d k t
  have pair (k t : ℕ) : basePair g h y k t*(Jint wt T (aOf k t) (qOf k t):ℂ)/den =
      (brList.map (fun d => F d k t)).sum := by
    let x := Real.log (aOf k t)
    let z := Real.log (qOf k t)
    let B := basePair g h y k t
    have list (u : List BrMon) :
        B*((u.map (fun d => d.c*x^d.m*z^d.n*htMoment wt T d.q)).sum:ℝ)/den =
        (u.map (fun d => F d k t)).sum := by
      induction u with
      | nil => simp
      | cons d ls ih =>
        simp only [List.map_cons,List.sum_cons,Complex.ofReal_add,mul_add,add_div,ih]
        congr 1
        have HH := brFactor_atom wt d ht B (x:ℂ) (z:ℂ)
        change B*((d.c*x^d.m*z^d.n*htMoment wt T d.q:ℝ):ℂ)/den =
          brFactor wt d T*((L*B)*((-(x/(L:ℂ)))^d.m/(d.m ! : ℂ))*((-(z/(L:ℂ)))^d.n/(d.n ! : ℂ)))
        push_cast
        calc _ = (d.c:ℂ)*B*(x:ℂ)^d.m*(z:ℂ)^d.n*(htMoment wt T d.q:ℂ)/den := by ring
             _ = _ := HH
    rw [Jint_list wt (zero_lt_one.trans ht)]; exact list brList
  change (∑ k ∈ s, ∑ t ∈ s, basePair g h y k t*(Jint wt T (aOf k t) (qOf k t):ℂ))/den = _
  simp only [Finset.sum_div,pair]
  rw [sum_list_pair]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  change (∑ k ∈ s, ∑ t ∈ s, brFactor wt d T*E d k t) = brFactor wt d T*(∑ k ∈ s, ∑ t ∈ s, E d k t)
  simp only [Finset.mul_sum]

def gammaLead (l r : Label) (i j : ℕ) (θ ρ : ℝ) (wt : Weight) : ℂ :=
  (brList.map (fun d => brLimit wt d*cc ρ d.m (fun a => cc ρ d.n (fun b => crossLimitC l r i j θ 0 (a+b) 0 0 a)))).sum

/-- RH asymptotic for the actual marked gamma-prediction pairing,
including every lower-order term in the BHB bracket. -/
theorem marked_M2pred_tendsto (rh : RiemannHypothesis) (l r : Label) (hl : ValidLabel l) (hr : ValidLabel r)
    (i j : ℕ) (wt : Weight) {θ ρ : ℝ} (hθ : 0<θ) (ht : θ≤1) (hρ : 0<ρ) (hρθ : (2*ρ)*θ≤1/100) :
    Tendsto (fun T => predPair (FortyBoxMellin.marked l (i+1) θ) (FortyBoxMellin.marked r (j+1) θ) wt θ T /
      ((T:ℂ)*(Real.log T:ℂ)^3)) atTop (nhds (gammaLead l r i j θ ρ wt)) := by
  let A := fun (d:BrMon) T => brFactor wt d T*gammaCoeff l r i j d.m d.n θ T
  let B := fun d : BrMon => brLimit wt d*cc ρ d.m (fun a => cc ρ d.n (fun b => crossLimitC l r i j θ 0 (a+b) 0 0 a))
  have hh (s : List BrMon) (hs : ∀ d ∈ s,d ∈ brList) :
      Tendsto (fun T : ℝ => (s.map (fun d => A d T)).sum) atTop (nhds (s.map B).sum) := by
    induction s with
    | nil => simpa only [List.map_nil,List.sum_nil] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℂ)) atTop (nhds 0))
    | cons d ds ih =>
      have HD := (brFactor_tendsto wt d (hs d (by simp))).mul
        (marked_gamma_moment_tendsto rh l r hl hr i j d.m d.n hθ ht hρ hρθ)
      exact HD.add (ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)))
  apply (hh brList (fun _ h => h)).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
  exact (pred_gamma_finite l r i j wt hT).symm
end FortyBoxGram.Physical
end
