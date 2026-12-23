import SynchronousBinary.Eight.Clocks.ClockPartitionNormalization

/-! An isometric rectangular matrix embeds the smaller matrix algebra as
a corner by a genuine nonunital star algebra homomorphism. -/
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Matrix
variable {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq J]
variable [CStarAlgebra A]

def matrixIsometryCornerHom (V : Matrix I J A) (hV : Vᴴ*V=1) :
    Matrix J J A →⋆ₙₐ[ℂ] Matrix I I A where
  toFun X := V*X*Vᴴ
  map_zero' := by simp
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_mul' X Y := by
    change V*(X*Y)*Vᴴ=(V*X*Vᴴ)*(V*Y*Vᴴ)
    symm
    calc
      _ = V*(X*(Vᴴ*V)*Y)*Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV,Matrix.mul_one]
  map_smul' c X := by simp only [Matrix.mul_smul,Matrix.smul_mul,MonoidHom.id_apply]
  map_star' X := by
    change V*Xᴴ*Vᴴ=(V*X*Vᴴ)ᴴ
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

end SynchronousBinary.MatrixAnalysis

namespace SynchronousBinary.ClockPartition
open Matrix
variable {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq J] [CStarAlgebra A]

def compressionHom (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1) :
    Matrix J J A →⋆ₙₐ[ℂ] Matrix (I ⊕ I) (I ⊕ I) A :=
  MatrixAnalysis.matrixIsometryCornerHom (columns p x) (columns_isometry p hp x hx hx1)

@[simp] lemma compressionHom_apply (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1) (X : Matrix J J A) :
    compressionHom p hp x hx hx1 X=compression p x X := rfl

end SynchronousBinary.ClockPartition
