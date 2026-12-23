import SynchronousBinary.Matrix.Projections.MatrixFrameEquiv

/-! Spectral sums in a matrix frame become the exact scalar diagonal matrices. -/
noncomputable section
namespace SynchronousBinary.MatrixFrame
open ProjectionCorner
variable {A I : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable [Fintype I] [DecidableEq I]

lemma coordinate_diagonal (L : A) (hL : IsStarProjection L) (W : I → A)
    (hgram : ∀ i j, star (W i)*W j=if i=j then L else 0)
    (c : I → ℂ) (i j : I) :
    star (W i)*(∑ k, c k • (W k*star (W k)))*W j=
      if i=j then c i • L else 0 := by
  calc
    _=∑ k, c k • ((star (W i)*W k)*(star (W k)*W j)) := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]
    _=_ := by
      by_cases hij : i=j
      · subst j; simp [hgram,hL.isIdempotentElem.eq]
      · simp [hgram,hL.isIdempotentElem.eq,hij]

theorem frame_diagonal (L : A) (hL : IsStarProjection L) (W : I → A)
    (hgram : ∀ i j, star (W i)*W j=if i=j then L else 0)
    (Φ : A ≃⋆ₐ[ℂ] Matrix I I (Corner L hL))
    (hΦ : ∀ a i j, (Φ a i j:A)=star (W i)*a*W j) (c : I → ℂ) :
    Φ (∑ i, c i • (W i*star (W i)))=Matrix.diagonal (fun i => c i • (1:Corner L hL)) := by
  ext i j
  rw [hΦ,coordinate_diagonal L hL W hgram]
  by_cases hij : i=j
  · subst j
    simp only [ite_true,Matrix.diagonal_apply_eq,corner_coe_smul,corner_coe_one]
  · simp only [if_neg hij,Matrix.diagonal_apply_ne _ hij,corner_coe_zero]

end SynchronousBinary.MatrixFrame
