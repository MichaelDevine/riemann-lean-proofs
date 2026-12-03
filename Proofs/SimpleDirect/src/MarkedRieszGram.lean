/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Full finite marked Gram rows represented by unmarked Riesz polynomials.
-/
import MarkedRieszSupport
namespace FortyBoxMarkedRiesz
open FortyBoxGram

def scaleCoeffs (d : ℚ) (v : Coefficients) : Coefficients :=
  v.map (fun z => (z.1,d*z.2))

theorem response_scale (m d : ℚ) (v : Coefficients) :
    response m (scaleCoeffs d v) = d*response m v := by
  induction v with
  | nil => simp [scaleCoeffs,response]
  | cons z v ih =>
    obtain ⟨s,a⟩ := z
    simp only [scaleCoeffs,List.map_cons,response] at *
    rw [ih]
    ring

theorem response_append (m : ℚ) (l r : Coefficients) :
    response m (l++r) = response m l + response m r := by
  induction l with
  | nil => simp [response]
  | cons z l ih =>
    obtain ⟨s,a⟩ := z
    simp [response,ih,add_assoc]

def Represents (f : ℕ → ℚ) : Prop :=
  ∃ v : Coefficients, (∀ z ∈ v, z.1 ≤ 22) ∧
    ∀ n : ℕ, f n = ((n+1:ℕ):ℚ) * response ((n+1:ℕ):ℚ) v

theorem represents_zero : Represents (fun _ => 0) :=
  ⟨[],by simp,by simp [response]⟩

theorem represents_add {f g : ℕ → ℚ} (hf : Represents f) (hg : Represents g) :
    Represents (fun n => f n + g n) := by
  obtain ⟨u,hu,hf⟩ := hf
  obtain ⟨v,hv,hg⟩ := hg
  refine ⟨u++v, ?_, fun n => ?_⟩
  · intro z hz
    exact (List.mem_append.mp hz).elim (hu z) (hv z)
  · change f n + g n = _
    rw [hf n,hg n,response_append,mul_add]

theorem term_represents (ls : List ℕ) (hs : ls ∈ families) (j : ℕ)
    (hdeg : j+markWeight ls+3 ≤ 22) (θ : ℚ) (t : Term) (ht : t ∈ terms [] ls) :
    Represents (fun n => evalTerm (n+1) j θ t) := by
  obtain ⟨ha,hv,_⟩ := shape_of_mem ls hs t ht
  by_cases hj : t.u ≤ (j:ℤ)
  · let h := (1-t.s).toNat
    let k := ((j:ℤ)-t.u).toNat
    let c := (-t.v).toNat
    have hA : 1-(h:ℤ) = t.s := by dsimp [h]; omega
    have hB : (j:ℤ)-(k:ℤ) = t.u := by dsimp [k]; omega
    obtain ⟨hp,hb⟩ := marked_term_degree ls hs t ht hdeg hj
    obtain ⟨l,hl,rep⟩ := beta_representative j h k c θ hp
    let C := t.coeff*((j.factorial:ℚ)/(k.factorial:ℚ))*θ^((c:ℤ)-t.s-t.u)
    refine ⟨scaleCoeffs C l, ?_, fun n => ?_⟩
    · intro z hz
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
      exact hb _ (hl s hs)
    · simp only [evalTerm,if_pos hv.le,response_scale]
      have hh := rep n
      rw [hA,hB] at hh
      change t.coeff * betaValue (n+1) j t.s t.u c θ = _
      rw [hh]
      unfold C
      ring
  · have hneg : (j:ℤ)-t.u < 0 := by omega
    simpa [evalTerm, hv.le, betaValue, hneg] using represents_zero

/-- All normalized unmarked/marked trace rows have a degree-22 polynomial
representative; every orthogonal clipped slope consequently annihilates them. -/
theorem gram_represents (ls : List ℕ) (hs : ls ∈ families) (j : ℕ)
    (hdeg : j+markWeight ls+3 ≤ 22) (θ : ℚ) :
    Represents (fun n => gram [] (n+1) ls j θ) := by
  have part : ∀ ts : List Term, (∀ t ∈ ts, t ∈ terms [] ls) →
      Represents (fun n => (ts.map (evalTerm (n+1) j θ)).sum) := by
    intro ts
    induction ts with
    | nil => intro _; simpa using represents_zero
    | cons t ts ih =>
      intro hall
      have first := term_represents ls hs j hdeg θ t (hall t (List.mem_cons_self ..))
      have rest := ih (fun a ha => hall a (List.mem_cons_of_mem _ ha))
      simpa only [List.map_cons,List.sum_cons] using represents_add first rest
  exact part _ (fun _ hm => hm)

theorem gram_represents_member (r : Array ℕ × ℕ) (hr : r ∈ M40Witness.allDetectors.toList)
    (hne : r.1.isEmpty = false) (θ : ℚ) :
    Represents (fun n => gram [] (n+1) r.1.toList r.2 θ) := by
  apply gram_represents
  · unfold families
    apply List.mem_filter.mpr
    constructor
    · simpa only [List.mem_eraseDups] using
        (List.mem_map.mpr ⟨r,hr,rfl⟩ : r.1.toList ∈ M40Witness.allDetectors.toList.map (fun s => s.1.toList))
    · simpa using hne
  · have hh := List.all_eq_true.mp degreeCheck_true r hr
    simpa [hne] using hh

end FortyBoxMarkedRiesz
