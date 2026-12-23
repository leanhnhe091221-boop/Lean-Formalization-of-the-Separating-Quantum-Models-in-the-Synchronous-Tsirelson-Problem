import SynchronousBinary.Six.Analysis.SixFamilyObstruction
import SynchronousBinary.Six.Clocks.SixPathInteraction
import SynchronousBinary.Matrix.Estimates.RectangularNormalizedTrace
import SynchronousBinary.Matrix.Projections.MatrixPolarSupport
import SynchronousBinary.Matrix.Projections.MatrixProjectionRankTrace

/-! The partition and effect objectives of `quotient.tex`. A supporting projection
need only fix its effect; costs are subtracted with nonnegative coefficients. In
matrices one may always choose the actual range projection. -/
noncomputable section
namespace SynchronousBinary.Six
open MatrixAnalysis
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {I A : Type*} [Fintype I]

structure Resolution (I A : Type*) [Fintype I] [Ring A] [StarRing A] extends Path.Partition I A where
  selfAdjoint : ∀ i, IsSelfAdjoint (proj i)

lemma Resolution.isProj [Ring A] [StarRing A] (F : Resolution I A) (i : I) : IsStarProjection (F.proj i) :=
  ⟨F.idem _, F.selfAdjoint _⟩

structure SupportedEffects (I A : Type*) [Fintype I] [Ring A] [StarRing A] [PartialOrder A] where
  effect : I → A
  cover : I → A
  positive : ∀ i, 0 ≤ effect i
  total : (∑ i, effect i) = 1
  projection : ∀ i, IsStarProjection (cover i)
  fixes : ∀ i, cover i*effect i = effect i

def quotientWeight (a b f : I → ℝ) (i j : I) : ℝ := (f i-f j)^2 / ((a i-a j)*(b i-b j))

def OrderedLists (a b : I → ℝ) := ∀ i j, i ≠ j → 0 < (a i-a j)*(b i-b j)

/-- Projection convention for `eq:quotient`, with `p=(1+R)/2`. On distinct
outcomes `τ(Fᵢ R Fⱼ R)/4 = τ(p Fᵢ p Fⱼ)`, and the two marginal arrays are free. -/
def partitionScore [Ring A] [StarRing A] [Algebra ℝ A] (τ : A →ₗ[ℝ] ℝ) (F : Resolution I A) (p : A)
    (w : Moments I) (l c : I → ℝ) := (∑ i, ∑ j, w i j * τ (p*F.proj i*p*F.proj j)) +
      (∑ i, l i * τ (p*F.proj i)) - ∑ i, c i * τ (F.proj i)

def effectScore [Ring A] [StarRing A] [Algebra ℝ A] [PartialOrder A] (τ : A →ₗ[ℝ] ℝ)
    (T : SupportedEffects I A) (w : Moments I) (l c : I → ℝ) :=
  (∑ i,∑ j, w i j*τ (T.effect i*T.effect j)) + (∑ i,l i*τ (T.effect i)) - ∑ i,c i*τ (T.cover i)

def mTrace (d : ℕ) : CMatrix d →ₗ[ℝ] ℝ := (matrixTraceRealCLM d).toLinearMap

@[simp] lemma mTrace_apply {d : ℕ} (a : CMatrix d) : mTrace d a = matrixTraceReal d a := rfl

lemma mTrace_norm {d : ℕ} (a : CMatrix d) : mTrace d a = (normalizedTrace a).re := by
  simp only [mTrace_apply, matrixTraceReal, normalizedTrace, Complex.div_natCast_re]

lemma mTrace_one {d : ℕ} (hd : 0 < d) : mTrace d 1 = 1 := by
  simp [mTrace_apply, matrixTraceReal, Matrix.trace_one, hd.ne']

/-- Hard direction of the comparison of two partitions after the small rotation,
written with a projection rather than its associated symmetry. -/
def QuotientComparison : Prop :=
  ∀ (I : Type) [Fintype I] (a b f : I → ℝ), OrderedLists a b → ∀ l c : I → ℝ,
    ∀ (M : FiniteModel) (F : Resolution I M.algebra.toStarSubalgebra) (p : M.algebra.toStarSubalgebra),
    IsStarProjection p → ∀ B : ℝ, B < partitionScore (realPartTrace M.trace.toLinearMap) F p (quotientWeight a b f) l c →
    ∃ (d : ℕ), 0 < d ∧ ∃ (E : Resolution I (CMatrix d)) (q : CMatrix d), IsStarProjection q ∧
      B < partitionScore (mTrace d) E q (quotientWeight a b f) l c

/-- The part of the support-charge comparison used to remove orthogonality. One
zero-cost label lets unused summands in the dilation be assigned to this outcome. -/
def ChargeComparison : Prop :=
  ∀ (I : Type) [Fintype I] (a b f : I → ℝ), OrderedLists a b → ∀ l c : I → ℝ,
    (∀ i, 0 ≤ c i) → (∃ i, c i = 0) → ∀ (M : FiniteModel) (T : SupportedEffects I M.algebra.toStarSubalgebra),
    ∀ B : ℝ, B < effectScore (realPartTrace M.trace.toLinearMap) T (quotientWeight a b f) l c →
    ∃ (d : ℕ), 0 < d ∧ ∃ E : SupportedEffects I (CMatrix d), B < effectScore (mTrace d) E (quotientWeight a b f) l c

end SynchronousBinary.Six
