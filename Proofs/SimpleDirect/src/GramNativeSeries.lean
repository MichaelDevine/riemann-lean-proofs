/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramRationalRays
open scoped BigOperators
noncomputable section
namespace FortyBoxGram.Series

abbrev Exponents := ℤ × ℤ × ℤ
abbrev Laurent := AddMonoidAlgebra ℚ Exponents
abbrev Taylor := PowerSeries Laurent

def mono (e : Exponents) (k : ℚ) : Laurent := AddMonoidAlgebra.single e k
def key (t : Term) : Exponents := (t.s,t.u,t.v)
def term (t : Term) : Taylor := PowerSeries.monomial t.degree (mono (key t) t.coeff)
def series (p : FortyBoxGram.Sum) : Taylor := (p.map term).sum

def eq4 (p q : Taylor) := ∀ n,n≤4 → PowerSeries.coeff n p=PowerSeries.coeff n q

theorem mono_mul (a b : Exponents) (c d : ℚ) : mono a c*mono b d=mono (a+b) (c*d) :=
  AddMonoidAlgebra.single_mul_single a b c d
theorem mono_add (a : Exponents) (c d : ℚ) : mono a (c+d)=mono a c+mono a d :=
  AddMonoidAlgebra.single_add a c d
theorem mono_zero (a : Exponents) : mono a 0=0 := AddMonoidAlgebra.single_zero a

theorem coeff_mul (p q : Taylor) (n : ℕ) : PowerSeries.coeff n (p*q)=
    ∑ k∈Finset.range (n+1),PowerSeries.coeff k p*PowerSeries.coeff (n-k) q := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i p*PowerSeries.coeff j q)]

theorem eq4_mul {a b c d : Taylor} (h : eq4 a b) (g : eq4 c d) : eq4 (a*c) (b*d) := by
  intro n hn
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl; intro k hk
  rw [h k (by have := Finset.mem_range.mp hk; omega),g (n-k) (by omega)]

theorem eq4_add {a b c d : Taylor} (h : eq4 a b) (g : eq4 c d) : eq4 (a+c) (b+d) := by
  intro n hn; simp only [map_add,h n hn,g n hn]

theorem eq4_trans {a b c : Taylor} (h : eq4 a b) (g : eq4 b c) : eq4 a c :=
  fun n hn => (h n hn).trans (g n hn)

private def merge (a b : Term) : Term :=
  ⟨a.coeff*b.coeff,a.degree+b.degree,a.s+b.s,a.u+b.u,a.v+b.v⟩

theorem term_mul (a b : Term) : term (merge a b)=term a*term b := by
  simp only [term,merge,PowerSeries.monomial_mul_monomial,mono_mul]; rfl

theorem series_append (p q : FortyBoxGram.Sum) : series (p++q)=series p+series q := by
  simp [series,List.sum_append]

private theorem times_inner (a : Term) (p : FortyBoxGram.Sum) :
    eq4 (series ((p.filter fun b => a.degree+b.degree≤4).map (merge a))) (term a*series p) := by
  induction p with
  | nil => intro n hn; simp [series]
  | cons b p ih =>
    intro n hn
    have hr : series (b::p)=term b+series p := by simp [series]
    rw [hr,mul_add,map_add,←ih n hn]
    by_cases h : a.degree+b.degree≤4
    · simp [h,series,map_add,term_mul]
    · have hne : n≠a.degree+b.degree := by omega
      rw [←term_mul]
      simp [h,term,merge,PowerSeries.coeff_monomial,hne]

theorem series_times (p q : FortyBoxGram.Sum) : eq4 (series (times p q)) (series p*series q) := by
  induction p with
  | nil => intro n hn; simp [series,times]
  | cons a p ih =>
    have e : times (a::p) q=((q.filter fun b => a.degree+b.degree≤4).map (merge a))++times p q := rfl
    have s : series (a::p)=term a+series p := by simp [series]
    rw [e,series_append,s,add_mul]
    exact eq4_add (times_inner a q) ih

theorem series_atom (c : ℚ) (n : ℕ) (s u v : ℤ) :
    series (atom c n s u v)=PowerSeries.monomial n (mono (s,u,v) c) := by simp [series,atom,term,key]

theorem series_scale (c : ℚ) (p : FortyBoxGram.Sum) : series (scale c p)=PowerSeries.C (mono (0,0,0) c)*series p := by
  induction p with
  | nil => simp [series,scale]
  | cons t p ih =>
    have hs : series (scale c (t::p))=
        term {t with coeff:=c*t.coeff}+series (scale c p) := by simp [series,scale]
    have ht : series (t::p)=term t+series p := by simp [series]
    rw [hs,ht,mul_add,ih]
    congr 1
    rw [←PowerSeries.monomial_zero_eq_C,term,term,PowerSeries.monomial_mul_monomial,mono_mul,zero_add]
    change (PowerSeries.monomial t.degree) (mono (key t) (c*t.coeff)) =
      (PowerSeries.monomial t.degree) (mono ((0:Exponents)+key t) (c*t.coeff))
    rw [zero_add]
end FortyBoxGram.Series
end
