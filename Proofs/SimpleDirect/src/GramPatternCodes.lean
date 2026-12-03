/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Enumerate the finitely many partial identifications of ordered prime slots. -/
import GramMatchingModel
open scoped BigOperators
namespace FortyBoxGram.Series
open FortyBoxGram.Pattern

abbrev Sites (m n : ℕ) := Finset (Fin m) × Finset (Fin n)
abbrev Shape (m n : ℕ) := Multiset (Sites m n)

def codeSite {m n : ℕ} (t : Match (Fin m) (Fin n)) (q : Joint t) : Sites m n :=
  (Finset.univ.filter (fun i => Sum.inl i = q), Finset.univ.filter (fun j => addr t j=q))
def shapes (m n : ℕ) : Multiset (Shape m n) :=
  (Finset.univ : Finset (Match (Fin m) (Fin n))).val.map (fun t =>
    (Finset.univ : Finset (Joint t)).val.map (codeSite t))

def lsite {m n : ℕ} (a : Fin m) : Sites m n := ({a},∅)
def rsite {m n : ℕ} (b : Fin n) : Sites m n := (∅,{b})
def pairSite {m n : ℕ} (a : Fin m) (b : Fin n) : Sites m n := ({a},{b})

def shapes00 : Multiset (Shape 0 0) := ([
    ([] : List (Sites 0 0))] : List (Shape 0 0))
theorem enumerate00 : shapes 0 0 = shapes00 := by decide +kernel

def shapes01 : Multiset (Shape 0 1) := ([
    ([rsite 0] : List (Sites 0 1))] : List (Shape 0 1))
theorem enumerate01 : shapes 0 1 = shapes01 := by decide +kernel

def shapes02 : Multiset (Shape 0 2) := ([
    ([rsite 0, rsite 1] : List (Sites 0 2))] : List (Shape 0 2))
theorem enumerate02 : shapes 0 2 = shapes02 := by decide +kernel

def shapes10 : Multiset (Shape 1 0) := ([
    ([lsite 0] : List (Sites 1 0))] : List (Shape 1 0))
theorem enumerate10 : shapes 1 0 = shapes10 := by decide +kernel

def shapes11 : Multiset (Shape 1 1) := ([
    ([lsite 0, rsite 0] : List (Sites 1 1)),
    ([pairSite 0 0] : List (Sites 1 1))] : List (Shape 1 1))
theorem enumerate11 : shapes 1 1 = shapes11 := by decide +kernel

def shapes12 : Multiset (Shape 1 2) := ([
    ([lsite 0, rsite 0, rsite 1] : List (Sites 1 2)),
    ([rsite 0, pairSite 0 1] : List (Sites 1 2)),
    ([pairSite 0 0, rsite 1] : List (Sites 1 2))] : List (Shape 1 2))
theorem enumerate12 : shapes 1 2 = shapes12 := by decide +kernel

def shapes20 : Multiset (Shape 2 0) := ([
    ([lsite 0, lsite 1] : List (Sites 2 0))] : List (Shape 2 0))
theorem enumerate20 : shapes 2 0 = shapes20 := by decide +kernel

def shapes21 : Multiset (Shape 2 1) := ([
    ([lsite 0, lsite 1, rsite 0] : List (Sites 2 1)),
    ([lsite 1, pairSite 0 0] : List (Sites 2 1)),
    ([lsite 0, pairSite 1 0] : List (Sites 2 1))] : List (Shape 2 1))
theorem enumerate21 : shapes 2 1 = shapes21 := by decide +kernel

def shapes22 : Multiset (Shape 2 2) := ([
    ([lsite 0, lsite 1, rsite 0, rsite 1] : List (Sites 2 2)),
    ([lsite 1, rsite 0, pairSite 0 1] : List (Sites 2 2)),
    ([lsite 0, rsite 0, pairSite 1 1] : List (Sites 2 2)),
    ([lsite 1, pairSite 0 0, rsite 1] : List (Sites 2 2)),
    ([pairSite 0 0, pairSite 1 1] : List (Sites 2 2)),
    ([lsite 0, pairSite 1 0, rsite 1] : List (Sites 2 2)),
    ([pairSite 1 0, pairSite 0 1] : List (Sites 2 2))] : List (Shape 2 2))
theorem enumerate22 : shapes 2 2 = shapes22 := by decide +kernel

end FortyBoxGram.Series
