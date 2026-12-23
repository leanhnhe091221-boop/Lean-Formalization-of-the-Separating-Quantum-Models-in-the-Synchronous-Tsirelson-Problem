import SynchronousBinary.Eight.Clocks.ClockPartitionCoefficients

/-! A partition-supported projection pulls back inside the coefficient
algebra itself, preserving the unnormalized matrix trace. -/
noncomputable section
namespace SynchronousBinary.ClockPartition
open Matrix
open scoped ComplexOrder
variable {I J A : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [DecidableEq I] [PartialOrder A] [StarOrderedRing A] in
lemma compression_supported (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1) (g : Matrix J J A) :
    compression p x (1 : Matrix J J A)*compression p x g=compression p x g := by
  let V : Matrix (I ⊕ I) J A := columns p x
  change (V*1*Vᴴ)*(V*g*Vᴴ)=V*g*Vᴴ
  rw [Matrix.mul_one]
  calc
    _=V*(Vᴴ*V)*g*Vᴴ := by simp only [Matrix.mul_assoc]
    _=_ := by rw [columns_isometry p hp x hx hx1,Matrix.mul_one]

omit [DecidableEq I] in
theorem supported_matrix_pullback (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (ρ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, ρ (a*b)=ρ (b*a))
    (X : Matrix (I ⊕ I) (I ⊕ I) A) (hX : IsStarProjection X)
    (hs : compression p x (1 : Matrix J J A)*X=X) :
    ∃ g : Matrix J J A, IsStarProjection g ∧
      g=(columns p x)ᴴ*X*columns p x ∧ compression p x g=X ∧
      (∑ j, ρ (g j j))=∑ i, ρ (X i i) := by
  let V : Matrix (I ⊕ I) J A := columns p x
  have hl : (V*Vᴴ)*X=X := by simpa only [compression,Matrix.mul_one] using hs
  have hr : X*(V*Vᴴ)=X := by
    have hh := congrArg Matrix.conjTranspose hl
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      show Xᴴ=X from hX.isSelfAdjoint] using hh
  let g := Vᴴ*X*V
  have hg : IsStarProjection g := by
    constructor
    · change (Vᴴ*X*V)*(Vᴴ*X*V)=Vᴴ*X*V
      calc
        _=Vᴴ*(X*(V*Vᴴ)*X)*V := by simp only [Matrix.mul_assoc]
        _=_ := by rw [hr,hX.isIdempotentElem.eq,Matrix.mul_assoc]
    · change (Vᴴ*X*V)ᴴ=Vᴴ*X*V
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,show Xᴴ=X from hX.isSelfAdjoint,Matrix.mul_assoc]
  have he : compression p x g=X := by
    change V*(Vᴴ*X*V)*Vᴴ=X
    calc
      _=(V*Vᴴ)*X*(V*Vᴴ) := by simp only [Matrix.mul_assoc]
      _=X := by rw [hl,hr]
  refine ⟨g,hg,rfl,he,?_⟩
  have ht := compression_trace p hp x hx hx1 ρ htr g
  rw [he] at ht
  exact ht.symm

end SynchronousBinary.ClockPartition
