/- Michael Devine, mike@circumjovial.com, https://circumjovial.com
   Column families of the degree-four localizer blocks, and degree and individual-side bandwidth
   for every word pair they emit. Degree-four companion of `FrontierSupports`.
   `lfColumns4 (some B)` is the FHLF2 family (horizontal words of at most two letters),
   `lfColumns4 none` is the LF3 family (horizontal words of at most three letters), and
   `cut4Columns s` is the VB4 family (pairs of words of at most two letters, of cost at most `s`
   and `10 - s`). Every emitted pair lands among the 580 words. -/
import Frontier580WordLookup
import FrontierSupports
open FrontierWords
namespace Frontier580
open Frontier318 (RawWord Pair Term Column normal swap plusPair wordPair lfTerms cutTerms kernelTerms
  directed taps tap_weight directed_mem)
set_option linter.unusedSimpArgs false

/-! ### The vanishing-box family of degree (2, 2) -/

def cut4Columns (s : ℕ) : List Pair :=
  let vs:=words4.filter (fun (w:RawWord)=>decide (w.length ≤ 2 ∧ cost w ≤ 10-s))
  (words4.filter (fun (w:RawWord)=>decide (w.length ≤ 2 ∧ cost w ≤ s))).flatMap
    (fun w=>vs.map (fun v=>(w,v)))

theorem cut4_bound {s : ℕ} {x : Pair} (hx : x∈cut4Columns s) :
    x.1∈words4 ∧ x.2∈words4 ∧ x.1.length ≤ 2 ∧ cost x.1 ≤ s ∧ x.2.length ≤ 2 ∧ cost x.2 ≤ 10-s := by
  obtain ⟨v,hv,h⟩:=List.mem_flatMap.mp hx
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp h
  simp [List.mem_filter] at hv hu
  exact ⟨hv.1,hu.1,hv.2.1,hv.2.2,hu.2.1,hu.2.2⟩

theorem cut4_permitted {s : ℕ} (hs : s ≤ 10) {a b : Pair} (ha : a∈cut4Columns s) (hb : b∈cut4Columns s)
    {t : Term} (ht : t∈cutTerms a b) : permitted4 t.2 := by
  obtain ⟨_,_,al,ac,ar,ad⟩:=cut4_bound ha
  obtain ⟨_,_,bl,bc,br,bd⟩:=cut4_bound hb
  simp [cutTerms] at ht; subst t
  simp [permitted4,cost,List.sum_append] at *; omega

/-! ### The Hermitian localizer families FHLF2 and LF3 -/

def lfColumns4 (B : Option ℕ) := (List.range 10).flatMap (fun a=>
  let h:=words.filter (fun (w:RawWord)=>decide (w.length ≤ (if B.isSome then 2 else 3) ∧
    cost w ≤ min (9-a) (B.getD 10)))
  let v:=match B with
    | none => []
    | some k => words.filter (fun (w:RawWord)=>decide (w.length=1 ∧ cost w ≤ min a (10-k)))
  (h.map (fun w=>(⟨a,false,w⟩ : Column)))++(v.map (fun w=>(⟨a,true,w⟩ : Column))))

def bound4 (B : Option ℕ) (c : Column) : Prop :=
  c.bin < 10 ∧ c.w∈words ∧
  (if c.anti then B.isSome=true ∧ c.w.length=1 ∧ cost c.w ≤ c.bin ∧ cost c.w ≤ 10-B.getD 10
   else c.w.length ≤ (if B.isSome then 2 else 3) ∧ cost c.w ≤ 9-c.bin ∧ cost c.w ≤ B.getD 10)

theorem column_bound4 {B : Option ℕ} {c : Column} (h : c ∈ lfColumns4 B) : bound4 B c := by
  obtain ⟨a,ha,hs⟩:=List.mem_flatMap.mp h
  rw [List.mem_range] at ha
  cases B with
  | none =>
    simp [List.mem_map,List.mem_filter] at hs
    obtain ⟨v,⟨hm,hd,hc⟩,rfl⟩:=hs
    simp [bound4,ha,hm,hd] at *; omega
  | some k =>
    simp [List.mem_append,List.mem_map,List.mem_filter] at hs
    rcases hs with ⟨v,⟨hm,hd,hc,hk⟩,rfl⟩ | ⟨v,⟨hm,hd,hc,hk⟩,rfl⟩ <;> simp [bound4,ha,hm,hd,hc,hk]

theorem wordPair_caps4 {B : Option ℕ} (hk : B.getD 10 ≤ 10) {p q : Column}
    (hp : bound4 B p) (hq : bound4 B q) :
    (wordPair p q).1.length ≤ 3 ∧ (wordPair p q).2.length ≤ 3 ∧
    cost (wordPair p q).1 ≤ 10 ∧ cost (wordPair p q).2 ≤ 10 ∧
    (q.bin ≤ p.bin → cost (wordPair p q).1+(p.bin-q.bin+1) ≤ 10) ∧
    (p.bin ≤ q.bin → cost (wordPair p q).2+(q.bin-p.bin+1) ≤ 10) := by
  cases B <;> cases ep:p.anti <;> cases eq:q.anti <;>
    simp [bound4,wordPair,normal,plusPair,swap,ep,eq,cost,List.sum_append] at * <;> omega

theorem lf4_permitted {B : Option ℕ} (hk : B.getD 10 ≤ 10) {p q : Column}
    (hp : p∈lfColumns4 B) (hq : q∈lfColumns4 B) (m : ℕ) {t : Term} (ht : t∈lfTerms m p q) :
    permitted4 t.2 := by
  obtain ⟨hl,hr,wl,wr,fw,rv⟩:=wordPair_caps4 hk (column_bound4 hp) (column_bound4 hq)
  obtain ⟨k,hk',rfl⟩:=List.mem_map.mp ht
  simp only [kernelTerms,List.mem_append,List.mem_singleton] at hk'
  rcases hk' with (rfl|ha)|hb
  · simp [permitted4,plusPair,wl,wr] <;> omega
  · obtain ⟨hb,c,hc,hh⟩:=directed_mem ha
    have h:=fw hb
    simp [permitted4,plusPair,hc,cost,List.sum_append] at *; omega
  · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hb
    obtain ⟨hb,c,hc,hh⟩:=directed_mem hv
    have h:=rv hb
    simp [permitted4,plusPair,swap,hc,cost,List.sum_append] at *; omega

#print axioms cut4_permitted
#print axioms lf4_permitted
end Frontier580
