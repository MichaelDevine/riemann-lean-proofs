/- Michael Devine, mike@circumjovial.com, https://circumjovial.com -/
import M40Clipped
import M40Enlargement
import M40StructuralMaps
import MarkedGramKernel

namespace M40FullTable

abbrev N := Fin 1661
abbrev J := Fin 218
abbrev WMat := Matrix N N ℚ

def label (j : J) : List Nat × Nat :=
  let a := M40Witness.allDetectors[j.val]?.getD (#[],0)
  (a.1.toList,a.2)

def word (j : N) : M40Ordinary.Word :=
  (M40Ordinary.words[j.val]?).getD .empty

def O : WMat := fun i j => M40Ordinary.ordinary (word i) (word j)
def K : WMat := fun i j => M40Maps.k (word i) (word j)
def Z : WMat := fun i j => M40Maps.z (word i) (word j)
def clipped : WMat := fun i j => M40Clipped.clippedEntry (word i) (word j)
def C : Matrix J N ℚ := fun i j => M40Mixed.mixed (label i).1 (label i).2 (word j)
def G : Matrix J J ℚ := fun i j => FortyBoxGram.gram (label i).1 (label i).2
  (label j).1 (label j).2 M40Mixed.θ

noncomputable def H : WMat := C.transpose * G⁻¹ * C + clipped

/-- A solver may provide any realisable coefficients without the need to identify an inverse.
In the Hilbert space of the detectors the difference H - approximateH is a Gram. -/
def approximateH (d : Matrix J N ℚ) : WMat :=
  C.transpose*d + d.transpose*C - d.transpose*G*d + clipped

def qform (B : WMat) (v : N → ℚ) : ℚ :=
  ∑ i, v i * ∑ j, B i j * v j

def rowBound (lo hi err : WMat) (d : N → ℚ) : ℚ :=
  ∑ i, ((∑ j, err i j*(lo j i+hi j i))/2 -
    ((qform hi (err i)-qform lo (err i))/d i + d i*(hi i i-lo i i))/4)

/-- For positive row gauges and real Gram multipliers P,N this is the repaired finite objective. -/
def score (lo positive negative : WMat) (d : N → ℚ) : ℚ :=
  (positive*lo).trace - ((negative+Z)*O).trace + rowBound lo O (K-positive+negative) d

end M40FullTable
