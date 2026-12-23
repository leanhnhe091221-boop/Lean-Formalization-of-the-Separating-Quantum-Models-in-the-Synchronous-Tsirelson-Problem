import SynchronousBinary.Matrix.Projections.MatrixFrameEquiv
import SynchronousBinary.Eight.Clocks.ClockScalarDefinitions

/-! Scalar columns in the actual matrix frame have exactly the paper's plane
matrices as their coordinates, including off-diagonal entries. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.MatrixFrame
open ProjectionCorner
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [Fintype I] [DecidableEq I]

theorem frame_scalar_columns (L : A) (hL : IsStarProjection L) (W : I ⊕ I → A)
    (hgram : ∀ i j, star (W i)*W j=if i=j then L else 0)
    (Φ : A ≃⋆ₐ[ℂ] Matrix (I ⊕ I) (I ⊕ I) (Corner L hL))
    (hΦ : ∀ a i j, (Φ a i j:A)=star (W i)*a*W j) (a b : I → ℂ) :
    Φ (∑ i, (a i • W (.inl i)+b i • W (.inr i))*star (a i • W (.inl i)+b i • W (.inr i)))=
      fun i j => ClockScalar.plane (Equiv.refl I)
        (fun k => a k*star (a k)) (fun k => a k*star (b k))
        (fun k => b k*star (a k)) (fun k => b k*star (b k)) i j • (1:Corner L hL) := by
  have he (i j : I ⊕ I) (k : I) :
      star (W i)*((a k • W (.inl k)+b k • W (.inr k))*
        star (a k • W (.inl k)+b k • W (.inr k)))*W j=
      (a k • (star (W i)*W (.inl k))+b k • (star (W i)*W (.inr k)))*
        (star (a k) • (star (W (.inl k))*W j)+star (b k) • (star (W (.inr k))*W j)) := by
    simp only [star_add,star_smul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]
  ext i j
  rw [hΦ]
  simp only [corner_coe_smul,corner_coe_one,Finset.mul_sum,Finset.sum_mul,he]
  rcases i with i|i <;> rcases j with j|j <;> by_cases hij : i=j
  all_goals first | subst j | skip
  all_goals simp [hgram,ClockScalar.plane,smul_mul_smul_comm,hL.isIdempotentElem.eq, *]
  all_goals simp_all only [smul_smul,mul_comm,if_neg]

end SynchronousBinary.MatrixFrame
