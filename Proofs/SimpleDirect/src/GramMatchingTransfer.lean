/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramMatchingModel
open scoped BigOperators
noncomputable section
namespace FortyBoxGram.Series

theorem eq4_refl (A : Taylor) : eq4 A A := fun _ _ => rfl

theorem series_one : series FortyBoxGram.one=1 := by
  rw [one,series_atom,PowerSeries.monomial_zero_eq_C]
  change PowerSeries.C (mono 0 1)=1
  rw [show mono (0:Exponents) 1=1 from AddMonoidAlgebra.one_def.symm,map_one]

private theorem fold_acc (s : List ℕ) (f : ℕ → FortyBoxGram.Sum) (F : ℕ → Taylor)
    (hf : ∀ i∈s,eq4 (series (f i)) (F i)) (p : FortyBoxGram.Sum) :
    eq4 (series (s.foldl (fun h r => times h (f r)) p)) (series p*(s.map F).prod) := by
  induction s generalizing p with
  | nil => simp [eq4_refl]
  | cons a l ih =>
    have h := ih (fun i hi => hf i (by simp [hi])) (times p (f a))
    simp only [List.foldl_cons,List.map_cons,List.prod_cons,←mul_assoc]
    exact eq4_trans h (eq4_mul (eq4_trans (series_times _ _) (eq4_mul (eq4_refl _) (hf a (by simp)))) (eq4_refl _))

theorem native_product (s : List ℕ) (f : ℕ → FortyBoxGram.Sum) (F : ℕ → Taylor)
    (hf : ∀ i∈s,eq4 (series (f i)) (F i)) : eq4 (series (product s f)) (s.map F).prod := by
  simpa only [product,series_one,one_mul] using fold_acc s f F hf FortyBoxGram.one

private theorem sum_blocks {α : Type*} (s : List α) (f : α → FortyBoxGram.Sum) (F : α → Taylor)
    (h : ∀ i∈s,eq4 (series (f i)) (F i)) : eq4 (series (s.flatMap f)) (s.map F).sum := by
  induction s with
  | nil => exact eq4_refl _
  | cons a l ih =>
    rw [List.flatMap_cons,series_append,List.map_cons,List.sum_cons]
    exact eq4_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

private def numericSingles (ls rs : List ℕ) (f g : ℕ → FortyBoxGram.Sum) :=
  (choices ls).flatMap fun i => (choices rs).flatMap fun j =>
    times (common i.1 j.1) (times (product i.2 f) (product j.2 g))

private def seriesSingles (ls rs : List ℕ) (F G : ℕ → Taylor) (C : ℕ → ℕ → Taylor) :=
  ((choices ls).map fun i => ((choices rs).map fun j =>
    C i.1 j.1*((i.2.map F).prod*(j.2.map G).prod)).sum).sum

private def numericDoubles (ls rs : List ℕ) : FortyBoxGram.Sum :=
  match ls,rs with
  | [a,b],[c,d] => times (common a c) (common b d) ++times (common a d) (common b c)
  | _,_ => []
private def seriesDoubles (ls rs : List ℕ) (C : ℕ → ℕ → Taylor) : Taylor :=
  match ls,rs with
  | [a,b],[c,d] => C a c*C b d+C a d*C b c
  | _,_ => 0

private theorem double_transfer (ls rs : List ℕ) (C : ℕ → ℕ → Taylor) (hc : ∀ a b,eq4 (series (common a b)) (C a b)) :
    eq4 (series (numericDoubles ls rs)) (seriesDoubles ls rs C) := by
  have D (a b c d : ℕ) : eq4 (series (times (common a b) (common c d))) (C a b*C c d) :=
    eq4_trans (series_times _ _) (eq4_mul (hc a b) (hc c d))
  unfold numericDoubles seriesDoubles
  split
  · rw [series_append]; exact eq4_add (D _ _ _ _) (D _ _ _ _)
  · exact eq4_refl _

private theorem unmatched_transfer (ls rs : List ℕ) (f g : ℕ → FortyBoxGram.Sum) (F G : ℕ → Taylor)
    (hf : ∀ a,eq4 (series (f a)) (F a)) (hg : ∀ b,eq4 (series (g b)) (G b)) :
    eq4 (series (times (product ls f) (product rs g))) ((ls.map F).prod*(rs.map G).prod) :=
  eq4_trans (series_times _ _) (eq4_mul (native_product ls f F fun i _ => hf i) (native_product rs g G fun i _ => hg i))

private theorem single_transfer (ls rs : List ℕ) (f g : ℕ → FortyBoxGram.Sum) (F G : ℕ → Taylor) (C : ℕ → ℕ → Taylor)
    (hf : ∀ a,eq4 (series (f a)) (F a)) (hg : ∀ b,eq4 (series (g b)) (G b))
    (hc : ∀ a b,eq4 (series (common a b)) (C a b)) :
    eq4 (series (numericSingles ls rs f g)) (seriesSingles ls rs F G C) := by
  unfold numericSingles seriesSingles
  apply sum_blocks
  intro i _
  apply sum_blocks
  intro j _
  exact eq4_trans (series_times _ _) (eq4_mul (hc i.1 j.1) (unmatched_transfer i.2 j.2 f g F G hf hg))

theorem matching_transfer (ls rs : List ℕ) (f g : ℕ → FortyBoxGram.Sum) (F G : ℕ → Taylor) (C : ℕ → ℕ → Taylor)
    (hf : ∀ a,eq4 (series (f a)) (F a)) (hg : ∀ b,eq4 (series (g b)) (G b))
    (hc : ∀ a b,eq4 (series (common a b)) (C a b)) :
    eq4 (series (matchings ls rs f g)) (matchingModel ls rs F G C) := by
  change eq4 (series ((times (product ls f) (product rs g)++numericSingles ls rs f g)++numericDoubles ls rs))
    ((ls.map F).prod*(rs.map G).prod+seriesSingles ls rs F G C+seriesDoubles ls rs C)
  rw [series_append,series_append]
  exact eq4_add (eq4_add (unmatched_transfer ls rs f g F G hf hg) (single_transfer ls rs f g F G C hf hg hc)) (double_transfer ls rs C hc)
end FortyBoxGram.Series
end
