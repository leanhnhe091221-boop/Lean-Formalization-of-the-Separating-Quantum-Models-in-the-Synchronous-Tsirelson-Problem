import SynchronousBinary.Tsirelson.AppendixB2Form
import SynchronousBinary.Tsirelson.AppendixBResidualData

/-! Exact integer form of Appendix B.2. Multiply the nonsymmetrized coefficient by
16 L² and the squared norms of the two original integer trial vectors. Here L
is a common multiple of the nonzero integer spectral gaps in the window. -/
namespace SynchronousBinary.Tsirelson.AppendixB

def gapScale : ℤ := 69720375229712477164533808935312303556800

def gapQuot (i j : ℤ) : ℤ := gapScale / (zig j - zig i)

def intJ (v : List ℤ) (i j : ℤ) : ℤ := site v i * site v j * gapQuot i j

def intComm (b : ℤ) (v : List ℤ) (i j : ℤ) : ℤ :=
  intJ v i (mate b j) - intJ v (mate b i) j

def intPath (v w : List ℤ) (i j : ℤ) : ℤ :=
  if max i j % 2 = 0 then 0 else site v i ^ 2 * site w j ^ 2

def intSkew (v w : List ℤ) (i : ℤ) : ℤ :=
  intJ v i (i+2) * (if i % 2 = 0 then -1 else 1) *
    (site w i ^ 2 + 2 * site w (i+1) ^ 2 + site w (i+2) ^ 2)

def intPair (v w : List ℤ) (i j : ℤ) : ℤ :=
  let C := intComm 0 w j i
  16 * gapScale ^ 2 * intPath v w i j +
    gapScale * (site v i * site v j) * (8 * intComm 1 w j i - 20 * C) -
    10 * intComm 1 v i j * C

def intRaw (v w : List ℤ) : ℤ :=
  allRows (fun i => 10 * gapScale * intSkew v w i + allRows (intPair v w i))

def intNorm (v : List ℤ) := allRows (fun i => site v i ^ 2)

def intDenom (v w : List ℤ) := 32 * gapScale ^ 2 * intNorm v * intNorm w

/-- Valid when the symmetric coefficient lies within 10⁻²³ of m/10²³. -/
def IntEnclosure (v w : List ℤ) (m : ℤ) : Prop :=
  (10^23 * (intRaw v w + intRaw w v) - m * intDenom v w).natAbs <
    (intDenom v w).natAbs

end SynchronousBinary.Tsirelson.AppendixB
