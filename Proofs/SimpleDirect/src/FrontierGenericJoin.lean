/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   The signed subset join of the marked mixed cubature in every external dimension.
   For each mask the integral of one stratum over a product of d sharp channels is the rational
   entry `part`; summed over all masks with signs it is the rational table entry `mixed` of the
   d-letter word. The cases d = 0, 1, 2, 3 are the joins of the degree-three proof, and d = 4 is
   the join that four-letter words need. Built on the general cubature engine of
   `FrontierParametricPrices`. -/
import FrontierSubsetJoin
import FrontierParametricPrices
noncomputable section
open FortyBoxMarked FortyBoxMarked.Mixed FrontierMixedTable
open scoped BigOperators
namespace FrontierCubature

/-! ### One stratum, for any mask in any dimension -/

theorem price_gen {d : ℕ} (l : Label) (n : ℕ) (s : Fin d → Bool) (c : Fin d → ℕ) :
    termPrices (genTerms s FrontierWords.psi θ beta radial (listOfLabel l) n) c s =
      part (listOfLabel l) (n + 1) (actWords d c s) (specWords d c s) := by
  rw [part_as, ← spec_price]
  cases l with
  | empty => exact algebra_genM0 s _ _ _ _ _ _ n c
  | one a => exact algebra_genM1 s _ _ _ _ _ _ n a c
  | two a b => exact algebra_genM2 s _ _ _ _ _ _ n a b c

theorem values_gen {d : ℕ} (l : Label) (n : ℕ) (s : Fin d → Bool) (t : Fin d → ℝ) :
    termValues (genTerms s FrontierWords.psi θ beta radial (listOfLabel l) n) s t =
      realPart l (n + 1) s t := by
  cases l with
  | empty => exact values_genM0 s n t
  | one a => exact values_genM1 s n a t
  | two a b => exact values_genM2 s n a b t

/-- The integral of one stratum is the rational split price, for every dimension and mask. -/
theorem integrate_gen {d : ℕ} (l : Label) (n : ℕ) (s : Fin d → Bool) (c : Fin d → ℕ) :
    rectangle d c (realPart l (n + 1) s) =
      (part (listOfLabel l) (n + 1) (actWords d c s) (specWords d c s) : ℝ) := by
  rw [← price_gen l n s c, ← integral_terms c s]
  exact congrArg (rectangle d c) (funext fun t => (values_gen l n s t).symm)

/-! ### Masks and splits -/

/-- Subsets of the coordinates as Boolean masks. -/
def maskEquiv (d : ℕ) : Finset (Fin d) ≃ (Fin d → Bool) where
  toFun S := fun i => decide (i ∈ S)
  invFun s := Finset.univ.filter fun i => s i = true
  left_inv S := by ext i; simp
  right_inv s := by funext i; simp

theorem mask_sum {d : ℕ} (F : (Fin d → Bool) → ℝ) :
    (∑ S : Finset (Fin d), F (fun i => decide (i ∈ S))) = ∑ s : Fin d → Bool, F s :=
  Fintype.sum_equiv (maskEquiv d) _ _ fun _ => rfl

theorem act_length {d : ℕ} (c : Fin d → ℕ) (s : Fin d → Bool) :
    (actWords d c s).length = ∑ i : Fin d, if s i = true then 1 else 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Fin.sum_univ_succ, ← ih (fun i => c i.succ) (fun i => s i.succ)]
    simp only [actWords]
    cases s 0
    · simp
    · simp only [ite_true, List.length_cons]; omega

theorem card_act {d : ℕ} (c : Fin d → ℕ) (S : Finset (Fin d)) :
    S.card = (actWords d c (fun i => decide (i ∈ S))).length := by
  rw [act_length]
  simp

private theorem sum_pairs {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.flatMap fun z => [f z, g z]).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.sum_append, List.sum_cons, List.sum_nil, List.map_cons, ih]
    ring

private theorem act_cons_true {d : ℕ} (c : Fin (d + 1) → ℕ) (s : Fin d → Bool) :
    actWords (d + 1) c (Fin.cons true s) = c 0 :: actWords d (fun i => c i.succ) s := by
  simp [actWords]

private theorem spec_cons_true {d : ℕ} (c : Fin (d + 1) → ℕ) (s : Fin d → Bool) :
    specWords (d + 1) c (Fin.cons true s) = specWords d (fun i => c i.succ) s := by
  simp [specWords]

private theorem act_cons_false {d : ℕ} (c : Fin (d + 1) → ℕ) (s : Fin d → Bool) :
    actWords (d + 1) c (Fin.cons false s) = actWords d (fun i => c i.succ) s := by
  simp [actWords]

private theorem spec_cons_false {d : ℕ} (c : Fin (d + 1) → ℕ) (s : Fin d → Bool) :
    specWords (d + 1) c (Fin.cons false s) = c 0 :: specWords d (fun i => c i.succ) s := by
  simp [specWords]

private theorem sum_cons {d : ℕ} (f : (Fin (d + 1) → Bool) → ℝ) :
    (∑ s : Fin (d + 1) → Bool, f s) =
      (∑ s : Fin d → Bool, f (Fin.cons true s)) + ∑ s : Fin d → Bool, f (Fin.cons false s) := by
  have h : (∑ s : Fin (d + 1) → Bool, f s) = ∑ b : Bool, ∑ s : Fin d → Bool, f (Fin.cons b s) := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)) _ _ (fun p => rfl)).symm
  rw [h, Fintype.sum_bool]

/-- The signed sum over masks is the signed sum over the splits of the word. -/
theorem split_sum {d : ℕ} (P : List ℕ → List ℕ → ℝ) (c : Fin d → ℕ) :
    (∑ s : Fin d → Bool, (-1 : ℝ) ^ (actWords d c s).length * P (actWords d c s) (specWords d c s)) =
      ((splits (List.ofFn c)).map fun z => (-1 : ℝ) ^ z.1.length * P z.1 z.2).sum := by
  induction d generalizing P with
  | zero =>
    rw [Fintype.sum_unique]
    simp [actWords, specWords, splits]
  | succ d ih =>
    have hs : ∀ (n : ℕ) (x : ℝ), (-1 : ℝ) ^ (n + 1) * x = (-1) ^ n * -x := fun n x => by ring
    rw [sum_cons]
    simp only [act_cons_true, spec_cons_true, act_cons_false, spec_cons_false, List.length_cons, hs]
    rw [List.ofFn_succ, splits, List.map_flatMap]
    simp only [List.map_cons, List.map_nil, List.length_cons, hs]
    rw [sum_pairs, ih (fun a b => -P (c 0 :: a) b) (fun i => c i.succ),
      ih (fun a b => P a (c 0 :: b)) (fun i => c i.succ)]

/-! ### The join -/

/-- In every dimension the integral of the complete kernel over a product of channels is the
rational table entry of the word made of those channels. -/
theorem join_gen {d : ℕ} (l : Label) (n : ℕ) (c : Fin d → ℕ) :
    rectangle d c (complete l n) = (mixed (listOfLabel l) (n + 1) (List.ofFn c) : ℝ) := by
  rw [rect_complete]
  simp_rw [integrate_gen, card_act c]
  rw [mask_sum (fun s => (-1 : ℝ) ^ (actWords d c s).length *
      ((part (listOfLabel l) (n + 1) (actWords d c s) (specWords d c s) : ℚ) : ℝ)),
    split_sum (fun a b => ((part (listOfLabel l) (n + 1) a b : ℚ) : ℝ)) c]
  unfold mixed
  rw [Rat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
  simp

/-- The join for four-letter words. -/
theorem join4 (l : Label) (n : ℕ) (c : Fin 4 → ℕ) :
    rectangle 4 c (complete l n) = (mixed (listOfLabel l) (n + 1) [c 0, c 1, c 2, c 3] : ℝ) := by
  have h := join_gen l n c
  have e : List.ofFn c = [c 0, c 1, c 2, c 3] := by
    simp [List.ofFn_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rwa [e] at h

#print axioms integrate_gen
#print axioms join_gen
#print axioms join4
end FrontierCubature
end
