/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import GramPulseFactorization
open scoped BigOperators
noncomputable section
namespace FortyBoxGram.Series
open Physical

def matchingModel (ls rs : List ℕ) (L R : ℕ → Taylor) (C : ℕ → ℕ → Taylor) : Taylor :=
  let sng := ((choices ls).map fun i => ((choices rs).map fun j =>
    C i.1 j.1*((i.2.map L).prod*(j.2.map R).prod)).sum).sum
  let dbl := match ls,rs with
    | [i,j],[k,n] => C i k*C j n+C i n*C j k
    | _,_ => 0
  (ls.map L).prod*(rs.map R).prod+sng+dbl

def physicalLeft (P : PrimeRole → ℕ → ℚ) (r : ℕ) : Taylor :=
  pulseSeries P .shared r+pulseSeries P .freeLeft r
def physicalRight (P : PrimeRole → ℕ → ℚ) (r : ℕ) : Taylor :=
  pulseSeries P .shared r+pulseSeries P .freeRight r
def physicalPair (P : PrimeRole → ℕ → ℚ) (r s : ℕ) : Taylor :=
  pulseSeries P .shared (r+s+1)+pulseSeries P .bothFree (r+s+1)
end FortyBoxGram.Series
end
