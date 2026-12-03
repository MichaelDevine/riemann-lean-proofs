/-
Michael Devine <mike@circumjovial.com> | https://circumjovial.com
Structural exponent bounds, without generating arithmetic kernel lists.
-/
import MarkedRieszBeta
namespace FortyBoxMarkedRiesz
open FortyBoxGram

def markWeight (l : List ℕ) : ℕ := (l.map (·+1)).sum

private def B (s u v w : ℤ) (xs : FortyBoxGram.Sum) : Prop :=
  ∀ t ∈ xs, t.s ≤ s ∧ t.u ≤ u ∧ t.v ≤ v ∧ w ≤ t.s+t.u+t.v+(t.degree:ℤ)

private theorem b_atom (x : ℚ) (n : ℕ) (a b c s u v w : ℤ)
    (h : a ≤ s ∧ b ≤ u ∧ c ≤ v ∧ w ≤ a+b+c+(n:ℤ)) : B s u v w (atom x n a b c) := by
  intro t ht
  have e : t = ⟨x,n,a,b,c⟩ := by simpa [atom] using ht
  subst t
  exact h

private theorem b_one : B 0 0 0 0 one :=
  b_atom 1 0 0 0 0 _ _ _ _ (by norm_num)

private theorem b_append {s u v w} {p q : FortyBoxGram.Sum} (hp : B s u v w p) (hq : B s u v w q) :
    B s u v w (p++q) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (hp t) (hq t)

private theorem b_flat {α : Type*} {s u v w} (l : List α) (f : α → FortyBoxGram.Sum)
    (h : ∀ z, B s u v w (f z)) : B s u v w (l.flatMap f) := by
  intro t ht
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp ht
  exact h z t hz

private theorem b_scale (x : ℚ) {s u v w} {p : FortyBoxGram.Sum} (hp : B s u v w p) :
    B s u v w (scale x p) := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  exact hp a ha

private theorem b_times {s u v w S U V W : ℤ} {p q : FortyBoxGram.Sum}
    (hp : B s u v w p) (hq : B S U V W q) :
    B (s+S) (u+U) (v+V) (w+W) (times p q) := by
  intro t ht
  obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp a ha
  obtain ⟨h₅,h₆,h₇,h₈⟩ := hq b (List.mem_filter.mp hb).1
  dsimp only
  push_cast
  omega

private theorem b_inv (left : Bool) (a : ℤ) (n : ℕ) :
    B 0 0 0 (-(n:ℤ)) (invShift left a n) := by
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  cases left <;> simp [invShift] <;> omega

private theorem b_vatom (r : ℕ) :
    B 0 0 0 (-((r+1:ℕ):ℤ)) (atom 1 0 0 0 (-((r+1:ℕ):ℤ))) :=
  b_atom 1 0 0 0 (-((r+1:ℕ):ℤ)) 0 0 0 (-((r+1:ℕ):ℤ)) (by simp)

private theorem b_uatom (r : ℕ) :
    B 0 0 0 (-((r+1:ℕ):ℤ)) (atom 1 0 0 (-((r+1:ℕ):ℤ)) 0) :=
  b_atom 1 0 0 (-((r+1:ℕ):ℤ)) 0 0 0 0 (-((r+1:ℕ):ℤ)) (by simp)

private theorem b_leftmark (b : ℤ) (r : ℕ) : B 0 0 0 (-((r+1:ℕ):ℤ)) (leftMark b r) := by
  apply b_scale
  apply b_append
  · exact b_vatom r
  · exact b_scale _ (b_inv _ _ _)

private theorem b_rightI (a c : ℤ) (r : ℕ) : B 0 0 0 (-((r+1:ℕ):ℤ)) (rightI a c r) := by
  apply b_scale
  apply b_append
  · apply b_append
    · exact b_append (b_vatom r) (b_uatom r)
    · exact b_scale _ (b_inv _ _ _)
  · exact b_scale _ (b_inv _ _ _)

private theorem b_rightJ (a : ℤ) (r : ℕ) : B 0 0 0 (-((r+1:ℕ):ℤ)) (rightJ a r) := by
  apply b_scale
  apply b_append
  · exact b_vatom r
  · exact b_scale _ (b_inv _ _ _)

private theorem b_product (ls : List ℕ) (f : ℕ → FortyBoxGram.Sum)
    (hf : ∀ r, B 0 0 0 (-((r+1:ℕ):ℤ)) (f r)) :
    B 0 0 0 (-(markWeight ls:ℤ)) (product ls f) := by
  have aux (xs : List ℕ) (p : FortyBoxGram.Sum) (w : ℤ) (hw : B 0 0 0 w p) :
      B 0 0 0 (w-(markWeight xs:ℤ)) (xs.foldl (fun q r => times q (f r)) p) := by
    induction xs generalizing p w with
    | nil => simpa [markWeight] using hw
    | cons r xs ih =>
      have hh : B 0 0 0 (w-((r+1:ℕ):ℤ)) (times p (f r)) := by
        simpa only [add_zero,sub_eq_add_neg] using b_times hw (hf r)
      have tt := ih (times p (f r)) _ hh
      have eq : w-(markWeight (r::xs):ℤ)=w-((r+1:ℕ):ℤ)-(markWeight xs:ℤ) := by
        simp [markWeight] <;> omega
      rw [eq]
      exact tt
  simpa [product] using aux ls one 0 b_one

private theorem when_empty_left (ls : List ℕ) (l r : ℕ → FortyBoxGram.Sum) :
    matchings [] ls l r = times one (product ls r) := by simp [matchings,choices,product]

private theorem when_empty_right (ls : List ℕ) (l r : ℕ → FortyBoxGram.Sum) :
    matchings ls [] l r = times (product ls l) one := by
  cases ls with
  | nil => simp [matchings,choices,product]
  | cons x xs => cases xs with
    | nil => simp [matchings,choices,product]
    | cons y ys => cases ys <;> simp [matchings,choices,product]

private theorem b_matchesL (ls : List ℕ) (l r : ℕ → FortyBoxGram.Sum)
    (hr : ∀ i, B 0 0 0 (-((i+1:ℕ):ℤ)) (r i)) :
    B 0 0 0 (-(markWeight ls:ℤ)) (matchings [] ls l r) := by
  rw [when_empty_left]
  simpa using b_times b_one (b_product ls r hr)

private theorem b_matchesR (ls : List ℕ) (l r : ℕ → FortyBoxGram.Sum)
    (hl : ∀ i, B 0 0 0 (-((i+1:ℕ):ℤ)) (l i)) :
    B 0 0 0 (-(markWeight ls:ℤ)) (matchings ls [] l r) := by
  rw [when_empty_right]
  simpa using b_times (b_product ls l hl) b_one

private theorem b_linL (a : ℤ) : B 1 0 0 1 (linearShift true a) := by
  apply b_append <;> apply b_atom <;> norm_num

private theorem b_linR (a : ℤ) : B 0 1 0 1 (linearShift false a) := by
  apply b_append <;> apply b_atom <;> norm_num

private theorem b_exp (a : ℤ) (N : ℕ) {p s u v w} (h : B s u v w p) :
    B s u v (w-(N:ℤ)) (expCoeff a N p) := by
  intro t ht
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hb,hN⟩ := List.mem_filter.mp hb
  have hN' : b.degree ≤ N := of_decide_eq_true hN
  obtain ⟨ha,hz,hv,hw⟩ := h b hb
  dsimp only
  omega

private theorem b_I (a b c k : ℤ) (ls rs : List ℕ) (W : ℕ)
    (hh : B 0 0 0 (-(W:ℤ)) (matchings ls rs (leftMark b) (rightI a c))) :
    B 1 1 (-1) (-3-(W:ℤ)) (iPart a b c k ls rs) := by
  have pref := b_atom ((b:ℚ)/((a+b:ℤ)*(b+c:ℤ):ℤ)) 0 0 (-1) (-1) 0 (-1) (-1) (-2) (by norm_num)
  have h := b_exp k 4 (b_times (b_times pref (b_times (b_linL b) (b_times (b_linR a) (b_linR c)))) hh)
  intro t ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h t ht
  omega

private theorem b_J (a b k : ℤ) (ls rs : List ℕ) (W : ℕ)
    (hh : B 0 0 0 (-(W:ℤ)) (matchings ls rs (leftMark b) (rightJ a))) :
    B 1 1 (-1) (-3-(W:ℤ)) (jPart a b k ls rs) := by
  have pref := b_atom ((1:ℚ)/(a+b:ℤ)) 0 0 0 (-1) 0 0 (-1) (-1) (by norm_num)
  have h := b_exp k 3 (b_times (b_times pref (b_times (b_linL b) (b_linR a))) hh)
  intro t ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h t ht
  omega

private theorem b_sumI (ls rs : List ℕ) (W : ℕ)
    (hh : ∀ a b c : ℤ, B 0 0 0 (-(W:ℤ)) (matchings ls rs (leftMark b) (rightI a c))) :
    B 1 1 (-1) (-3-(W:ℤ)) (sumI ls rs) := by
  apply b_flat; intro x
  apply b_flat; intro y
  apply b_flat; intro z
  apply b_scale
  apply b_append
  · apply b_append <;> exact b_I _ _ _ _ _ _ _ (hh _ _ _)
  · exact b_I _ _ _ _ _ _ _ (hh _ _ _)

private theorem b_sumJ (ls rs : List ℕ) (W : ℕ)
    (hh : ∀ a b : ℤ, B 0 0 0 (-(W:ℤ)) (matchings ls rs (leftMark b) (rightJ a))) :
    B 1 1 (-1) (-3-(W:ℤ)) (sumJ ls rs) := by
  apply b_flat; intro x
  apply b_flat; intro y
  apply b_scale
  apply b_append <;> exact b_J _ _ _ _ _ _ (hh _ _)

private def Z (ts : FortyBoxGram.Sum) := ∀ t∈ts, t.degree=0

private theorem z_exp (k : ℤ) (n : ℕ) (p : FortyBoxGram.Sum) : Z (expCoeff k n p) := by
  intro t ht
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
  rfl

private theorem z_scale (k : ℚ) {p : FortyBoxGram.Sum} (hp : Z p) : Z (scale k p) := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  exact hp a ha

private theorem z_app {p q : FortyBoxGram.Sum} (hp : Z p) (hq : Z q) : Z (p++q) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (hp t) (hq t)

private theorem z_flat {α : Type*} (l : List α) (f : α → FortyBoxGram.Sum)
    (hf : ∀ x, Z (f x)) : Z (l.flatMap f) := by
  intro t ht
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp ht
  exact hf x t hx

private theorem z_I (ls rs : List ℕ) : Z (sumI ls rs) := by
  unfold sumI
  apply z_flat; intro x
  apply z_flat; intro y
  apply z_flat; intro z
  apply z_scale
  apply z_app
  · apply z_app <;> apply z_exp
  · apply z_exp

private theorem z_J (ls rs : List ℕ) : Z (sumJ ls rs) := by
  unfold sumJ
  apply z_flat; intro x
  apply z_flat; intro y
  apply z_scale
  apply z_app <;> apply z_exp

theorem all_unmarked_shapes (ls : List ℕ) (t : Term) (ht : t ∈ terms [] ls) :
    t.s ≤ 1 ∧ t.v < 0 ∧ -3-(markWeight ls:ℤ) ≤ t.s+t.u+t.v := by
  rcases List.mem_append.mp ht with hx | hJ
  · rcases List.mem_append.mp hx with hI | hs
    · obtain ⟨ha,_,hc,hz⟩ := b_sumI [] ls (markWeight ls)
        (fun a b c => b_matchesL _ _ _ (b_rightI a c)) t hI
      have hdeg := z_I [] ls t hI
      rw [hdeg] at hz
      omega
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
      obtain ⟨_,hu,hv,hw⟩ := b_sumI ls [] (markWeight ls)
        (fun a b c => b_matchesR _ _ _ (b_leftmark b)) z hz
      have hdeg := z_I ls [] z hz
      rw [hdeg] at hw
      dsimp only
      omega
  · obtain ⟨ha,_,hv,hw⟩ := b_sumJ [] ls (markWeight ls)
      (fun a b => b_matchesL _ _ _ (b_rightJ a)) t hJ
    have hdeg := z_J [] ls t hJ
    rw [hdeg] at hw
    omega

end FortyBoxMarkedRiesz
