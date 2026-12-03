/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import Mathlib

noncomputable section
open Classical
namespace FortyBoxGram.Pattern

/-- A right label is matched to at most one left label. Ordered labels
have their own indices, even when their pulse degrees agree. -/
abbrev Match (L R : Type*) := {t : R → Option L //
  ∀ j k i, t j=some i → t k=some i → j=k}
abbrev Fresh {L R : Type*} (t : Match L R) := {j : R // t.1 j=none}
abbrev Joint {L R : Type*} (t : Match L R) := Sum L (Fresh t)

def addr {L R : Type*} (t : Match L R) (j : R) : Joint t :=
  match h : t.1 j with
  | some i => Sum.inl i
  | none => Sum.inr ⟨j,h⟩

theorem addr_some {L R : Type*} (t : Match L R) {j : R} {i : L}
    (h : t.1 j=some i) : addr t j = Sum.inl i := by
  unfold addr
  split <;> simp_all
theorem addr_none {L R : Type*} (t : Match L R) {j : R}
    (h : t.1 j=none) : addr t j = Sum.inr ⟨j,h⟩ := by
  unfold addr
  split <;> simp_all

theorem addr_inl {L R : Type*} (t : Match L R) (j : R) (i : L) :
    addr t j=Sum.inl i ↔ t.1 j=some i := by
  cases h : t.1 j with
  | none => simp [addr_none t h,h]
  | some k => simp [addr_some t h,h]

theorem addr_injective {L R : Type*} (t : Match L R) : Function.Injective (addr t) := by
  intro j k he
  cases hj : t.1 j with
  | some i =>
    exact t.2 j k i hj ((addr_inl t k i).mp (he.symm.trans (addr_some t hj)))
  | none =>
    cases hk : t.1 k with
    | some i => rw [addr_none t hj,addr_some t hk] at he; contradiction
    | none =>
      rw [addr_none t hj,addr_none t hk] at he
      exact congrArg Subtype.val (Sum.inr.inj he)

def Fits {L R A : Type*} (t : Match L R) (w : (L ↪ A) × (R ↪ A)) : Prop :=
  ∀ j i, t.1 j=some i ↔ w.2 j=w.1 i

def join {L R A : Type*} (t : Match L R) (w : {w : (L ↪ A) × (R ↪ A) // Fits t w}) :
    Joint t ↪ A where
  toFun := Sum.elim w.1.1 (fun j => w.1.2 j.1)
  inj' := by
    intro a b he
    cases a with
    | inl i =>
      cases b with
      | inl k => exact congrArg Sum.inl (w.1.1.injective he)
      | inr j =>
        have h := (w.2 j.1 i).mpr he.symm
        rw [j.2] at h
        contradiction
    | inr j =>
      cases b with
      | inl i =>
        have h := (w.2 j.1 i).mpr he
        rw [j.2] at h
        contradiction
      | inr k => exact congrArg Sum.inr (Subtype.ext (w.1.2.injective he))

def split {L R A : Type*} (t : Match L R) (z : Joint t ↪ A) :
    {w : (L ↪ A) × (R ↪ A) // Fits t w} :=
  ⟨(⟨fun i => z (Sum.inl i),z.injective.comp Sum.inl_injective⟩,
    ⟨fun j => z (addr t j),z.injective.comp (addr_injective t)⟩),
    fun j i => (addr_inl t j i).symm.trans z.injective.eq_iff.symm⟩

/-- For any permitted cross matching there is exactly one independent
distinct-prime tuple on the joint coordinates. There is no factorial
or binomial weight in this equivalence. -/
def assignmentEquiv {L R A : Type*} (t : Match L R) :
    {w : (L ↪ A) × (R ↪ A) // Fits t w} ≃ (Joint t ↪ A) where
  toFun := join t
  invFun := split t
  left_inv := by
    intro w
    apply Subtype.ext
    apply Prod.ext
    · ext i; rfl
    · ext j
      cases hj : t.1 j with
      | none =>
        change join t w (addr t j) = w.1.2 j
        rw [addr_none t hj]; rfl
      | some i =>
        change join t w (addr t j) = w.1.2 j
        rw [addr_some t hj]
        exact ((w.2 j i).mp hj).symm
  right_inv := by
    intro z
    ext a
    cases a with
    | inl i => rfl
    | inr j =>
      change z (addr t j.1) = z (Sum.inr j)
      rw [addr_none t j.2]

def readMatch {L R A : Type*} (w : (L ↪ A) × (R ↪ A)) : Match L R := by
  let t := fun j : R => if h : ∃ i, w.2 j=w.1 i then some h.choose else none
  have key (j : R) (i : L) : t j=some i ↔ w.2 j=w.1 i := by
    dsimp [t]
    split_ifs with h
    · constructor
      · intro he; rw [←Option.some.inj he]; exact h.choose_spec
      · intro he
        exact congrArg some (w.1.injective (h.choose_spec.symm.trans he))
    · constructor
      · intro he; contradiction
      · intro he; exact (h ⟨i,he⟩).elim
  exact ⟨t,fun j k i hj hk => w.2.injective (((key j i).mp hj).trans ((key k i).mp hk).symm)⟩

theorem readMatch_fits {L R A : Type*} (w : (L ↪ A) × (R ↪ A)) : Fits (readMatch w) w := by
  intro j i
  change (if h : ∃ k, w.2 j=w.1 k then some h.choose else none)=some i ↔ w.2 j=w.1 i
  split_ifs with h
  · constructor
    · intro he; rw [←Option.some.inj he]; exact h.choose_spec
    · intro he; exact congrArg some (w.1.injective (h.choose_spec.symm.trans he))
  · constructor
    · intro he; contradiction
    · intro he; exact (h ⟨i,he⟩).elim

theorem fits_unique {L R A : Type*} {s t : Match L R} {w : (L ↪ A) × (R ↪ A)}
    (hs : Fits s w) (ht : Fits t w) : s=t := by
  apply Subtype.ext
  funext j
  cases h : s.1 j with
  | some i => exact ((ht j i).mpr ((hs j i).mp h)).symm
  | none =>
    cases h' : t.1 j with
    | none => rfl
    | some i => have he := (hs j i).mpr ((ht j i).mp h'); rw [h] at he; contradiction

end FortyBoxGram.Pattern
end
