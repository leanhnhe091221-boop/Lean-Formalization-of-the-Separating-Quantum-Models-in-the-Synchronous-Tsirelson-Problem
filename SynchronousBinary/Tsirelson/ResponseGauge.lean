import SynchronousBinary.Tsirelson.ResponseAlgebra
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Operator.Basic

/-! Physical identities used in Lemma 7.2. The generators absorb the
factor of i. In particular they send Hermitian inputs to skew inputs. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response

/-- Fixed physical maps, with the trace adjoint relation written as a
partial trace identity so it makes sense over arbitrary auxiliary rings. -/
structure Frame (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] where
  w : Fin 4 → ℝ
  b : ℝ
  s : Fin 4 → A
  E : A →L[ℝ] A
  T : Fin 4 → A →L[ℝ] A
  U : Fin 4 → A →L[ℝ] A
  star_s : ∀ i, star (s i) = s i
  sq_s : ∀ i, s i * s i = 1
  base : ∑ i, w i • s i = b • (1 : A)
  idem : ∀ x, E (E x) = E x
  star_E : ∀ x, E (star x) = star (E x)
  E_s : ∀ i x, E (bracket (s i) x) = 0
  E_br : ∀ x y, E (bracket (E x) y) = bracket (E x) (E y)
  adj : ∀ i x y, E (bracket (T i x) y) = E (bracket x (U i y))
  E_U : ∀ i x, E (U i x) = 0
  star_T : ∀ i x, T i (star x) = -star (T i x)
  star_U : ∀ i x, U i (star x) = -star (U i x)
  lift : ∀ x, ∑ i, w i • bracket (T i x) (s i) = x - E x
  dual : ∀ x, ∑ i, w i • U i (bracket x (s i)) = E x - x

/-- Exactness at the middle term of the tangent complex. -/
def Frame.OrbitExact {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
    (F : Frame A) : Prop :=
  ∀ v : Fin 4 → A, (∀ i, F.s i * v i + v i * F.s i = 0) →
    ∑ i, F.w i • v i = 0 →
    ∃ g : A, F.E g = 0 ∧ ∀ i, bracket g (F.s i) = v i

end SynchronousBinary.Tsirelson.Response
