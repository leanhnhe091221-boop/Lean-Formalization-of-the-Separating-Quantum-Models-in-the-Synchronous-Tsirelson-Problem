import Mathlib.Data.Matrix.Basic
import SynchronousBinary.Shared.Correlations.WordFiltration
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Defs

/-! Fixed algebraic definitions for the four-projection graded argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.FourGraded
open FourWordSpan
variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

abbrev FormalWords (K : Type*) [CommRing K] := List (Fin 4) →₀ K

-- Fix the additive-group instance before forming submodule quotients.
-- The field's semiring and ring paths otherwise obstruct instance search.
instance formalWordsAddCommGroup : AddCommGroup (FormalWords K) := by
  exact Finsupp.instAddCommGroup

def letterWord (K : Type*) [CommRing K] (w : List (Fin 4)) : FormalWords K :=
  Finsupp.single w 1

def homogeneousSpace (K : Type*) [CommRing K] (k : ℕ) : Submodule K (FormalWords K) :=
  Submodule.span K {p | ∃ w : List (Fin 4), w.length = k ∧ p = letterWord K w}

def formalEval (P : Fin 4 → A) : FormalWords K →ₗ[K] A :=
  Finsupp.linearCombination K (wordValue P)

def squareRelation (K : Type*) [CommRing K] (u v : List (Fin 4)) (i : Fin 4) :
    FormalWords K := letterWord K (u++[i,i]++v)

def commutatorRelation (c : Fin 4 → Fin 4 → K) (u v : List (Fin 4)) (i : Fin 4) :
    FormalWords K := ∑ j, c i j •
      (letterWord K (u++[i,j]++v) - letterWord K (u++[j,i]++v))

def relationSpace (c : Fin 4 → Fin 4 → K) (k : ℕ) : Submodule K (FormalWords K) :=
  Submodule.span K {p | ∃ (u v : List (Fin 4)) (i : Fin 4),
    u.length+v.length+2=k ∧
      (p=squareRelation K u v i ∨ p=commutatorRelation c u v i)}

/-- The subspace of new directions in degree `k+1`. This is the image of
`F_(k+1)` in `A / F_k`, hence canonically the successive filtration quotient. -/
def newDirections (P : Fin 4 → A) (k : ℕ) :
    Submodule K (A ⧸ wordSpace (K := K) P k) :=
  (wordSpace P (k+1)).map (wordSpace (K := K) P k).mkQ

def degreeRelations (c : Fin 4 → Fin 4 → K) (k : ℕ) :
    Submodule K (homogeneousSpace K k) :=
  (relationSpace c k).comap (homogeneousSpace K k).subtype

abbrev DegreeQuotient (c : Fin 4 → Fin 4 → K) (k : ℕ) :=
  homogeneousSpace K k ⧸ degreeRelations c k

def gradedEval (P : Fin 4 → A) (k : ℕ) :
    homogeneousSpace K (k+1) →ₗ[K] (A ⧸ wordSpace (K := K) P k) :=
  (wordSpace (K := K) P k).mkQ.comp
    ((formalEval P).comp (homogeneousSpace K (k+1)).subtype)

abbrev RelationIndex (d : ℕ) :=
  (p : Fin (d+1)) × (List.Vector (Fin 4) p.val) ×
    (List.Vector (Fin 4) (d-p.val)) × Fin 4 × Bool

def relationColumn (c : Fin 4 → Fin 4 → K) (d : ℕ) (t : RelationIndex d) : FormalWords K :=
  if t.2.2.2.2 then squareRelation K t.2.1.val t.2.2.1.val t.2.2.2.1
  else commutatorRelation c t.2.1.val t.2.2.1.val t.2.2.2.1

def relationMatrix (c : Fin 4 → Fin 4 → K) (d : ℕ) :
    Matrix (List.Vector (Fin 4) (d+2)) (RelationIndex d) K :=
  fun w t => relationColumn c d t w.val

end SynchronousBinary.FourGraded
