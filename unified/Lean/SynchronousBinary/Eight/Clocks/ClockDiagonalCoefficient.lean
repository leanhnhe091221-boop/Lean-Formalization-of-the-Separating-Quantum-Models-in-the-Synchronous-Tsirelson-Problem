import SynchronousBinary.Eight.Clocks.ClockTraceDefinitions
import SynchronousBinary.Shared.Projections.DiagonalTraceExpansion
import SynchronousBinary.Eight.Clocks.ClockPartitionCoefficients

/-! The clock Hamiltonian is gamma*A0-Y, and its actual spectral quadratic
coefficient is the explicit positive/negative coordinate block sum. -/
noncomputable section
namespace SynchronousBinary.ClockTrace
open scoped ComplexOrder BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem hamiltonian_eq_clock (γ : ℝ) (x : I → ℝ) :
    hamiltonian γ x=γ • ClockScalar.A x (Equiv.refl I)-ClockScalar.Y x := by
  ext i j
  cases i <;> cases j <;>
    simp [hamiltonian,MatrixSpectral.scalarDiagonal,levels,ClockScalar.A,ClockScalar.Y,
      ClockScalar.plane,Matrix.diagonal_apply,Complex.coe_smul] <;>
    split_ifs <;> simp_all

lemma levels_ne_zero (γ : ℝ) (hγ : 0<γ) (x : I → ℝ) (hx : ∀ i, 0<x i) :
    ∀ i, levels γ x i≠0 := by
  intro i
  cases i with
  | inl i => exact ne_of_gt (mul_pos hγ (hx i))
  | inr i => exact neg_ne_zero.mpr (ne_of_gt (hx i))

lemma positiveDiagonal_levels (γ : ℝ) (hγ : 0<γ) (x : I → ℝ) (hx : ∀ i, 0<x i) :
    MatrixSpectral.positiveDiagonal (levels γ x)=horizontal (I := I) := by
  unfold MatrixSpectral.positiveDiagonal horizontal
  congr 1
  funext i
  cases i with
  | inl i => simp [levels,mul_pos hγ (hx i)]
  | inr i => simp [levels,not_lt_of_ge (neg_nonpos.mpr (hx i).le)]

lemma diagonalQuadratic_levels {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ρ : A →ₚ[ℂ] ℂ) (γ : ℝ) (hγ : 0<γ) (x : I → ℝ) (hx : ∀ i, 0<x i)
    (X : Matrix (I ⊕ I) (I ⊕ I) A) :
    MatrixSpectral.diagonalQuadratic ρ (levels γ x) X=ClockPartition.quadratic ρ γ x X := by
  have hp (i : I) : 0<γ*x i := mul_pos hγ (hx i)
  have hn (i : I) : -x i<0 := neg_neg_of_pos (hx i)
  have hnp (i : I) : ¬γ*x i<0 := not_lt_of_ge (hp i).le
  have hnn (i : I) : ¬0< -x i := not_lt_of_ge (hn i).le
  classical
  simp only [MatrixSpectral.diagonalQuadratic,Finset.sum_filter,Fintype.sum_sum_type]
  simp [levels,hp,hn,hnp,hnn,sub_neg_eq_add,ClockPartition.quadratic]

end SynchronousBinary.ClockTrace
