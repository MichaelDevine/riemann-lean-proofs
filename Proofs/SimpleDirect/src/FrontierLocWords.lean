/- Michael Devine · mike@circumjovial.com · https://circumjovial.com
   Both orientations of any admissible ten-bin prime word in the RH localizer. -/
import FrontierWords
noncomputable section
open Distinct67
open scoped BigOperators
namespace Frontier318
abbrev Channel := Fin 20
def letters (i : Channel) := FrontierWords.letter i
def indexLetter (c : ℕ) : Channel := ⟨c%20,Nat.mod_lt _ (by decide)⟩
def exponents : List ℕ → Channel →₀ ℕ
  | [] => 0
  | c::cs => Finsupp.single (indexLetter c) 1 + exponents cs
def loc (anti : Bool) (v : List ℕ) : Loc 20 :=
  ⟨anti, MvPolynomial.monomial (exponents v) 1⟩

theorem physical_monomial {v : List ℕ} (hv : ∀ i∈v,i < 20) :
    monoWord letters (exponents v)=FrontierWords.word v := by
  induction v with
  | nil => simp [monoWord,exponents,FrontierWords.word]
  | cons c cs ih =>
    have hc := hv c (by simp)
    have hs := ih (fun i h=>hv i (by simp [h]))
    change (Finsupp.toMultiset (Finsupp.single (indexLetter c) 1+exponents cs)).map letters=_
    rw [Finsupp.toMultiset_add,Multiset.map_add,Finsupp.toMultiset_single]
    simp [FrontierWords.word,letters,indexLetter,Nat.mod_eq_of_lt hc]
    exact hs

theorem loc_len {v : List ℕ} (hv : v∈FrontierWords.words) (anti : Bool) :
    lpLenLE letters (loc anti v).p 1 := by
  intro m hm
  have h : exponents v=m := by simpa [loc] using hm
  subst m
  have hc := FrontierWords.listed_valid hv
  simp only [FrontierWords.valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  rw [←WPA.monoWord_len',physical_monomial hc.1]
  exact (FrontierWords.admissible hv).2

def value (letter : ℕ→ℂ) (u : List ℕ) := (u.map letter).prod
def field (ψ T : ℝ) (z : ℂ) (c : ℕ) := (FrontierWords.letter c).eval ψ T z

theorem word_value (ψ T : ℝ) (z : ℂ) (u : List ℕ) :
    (FrontierWords.word u).eval ψ T z =value (field ψ T z) u := by
  induction u with
  | nil => simp [FrontierWords.word,Word.eval,value]
  | cons a w ih =>
    simp only [FrontierWords.word,Word.eval,Multiset.map_cons,Multiset.prod_cons,value,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]; rfl

theorem loc_value {v : List ℕ} (hv : v∈FrontierWords.words)
    (anti : Bool) (ψ T : ℝ) (z : ℂ) :
    (loc anti v).eval letters ψ T z=if anti then star (value (field ψ T z) v) else value (field ψ T z) v := by
  have hc:=FrontierWords.listed_valid hv
  simp only [FrontierWords.valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  have h := WPA.monoWord_eval' letters ψ T z (exponents v)
  rw [physical_monomial hc.1,word_value] at h
  simp [Loc.eval,loc,lpEval,MvPolynomial.aeval_monomial,h]

#print axioms loc_value
#print axioms loc_len
end Frontier318
end
