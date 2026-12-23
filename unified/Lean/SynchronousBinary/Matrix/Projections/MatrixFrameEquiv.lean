import SynchronousBinary.Matrix.Projections.MatrixFrame

/-! A complete family of partial-isometry columns gives an actual star algebra
equivalence with matrices over the projection corner. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.MatrixFrame
open ProjectionCorner
variable {A I : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable [Fintype I] [DecidableEq I]

theorem exists_corner_matrix_equiv (L : A) (hL : IsStarProjection L) (W : I → A)
    (hWL : ∀ i, W i*L=W i)
    (hgram : ∀ i j, star (W i)*W j=if i=j then L else 0)
    (hsum : (∑ i, W i*star (W i))=1) :
    ∃ Φ : A ≃⋆ₐ[ℂ] Matrix I I (Corner L hL),
      (∀ a i j, (Φ a i j:A)=star (W i)*a*W j) ∧
      (∀ c, Φ.symm c=∑ i, ∑ j, W i*(c i j:A)*star (W j)) := by
  have hLs (i : I) : L*star (W i)=star (W i) := by
    simpa only [star_mul,star_star,hL.isSelfAdjoint.star_eq] using congrArg star (hWL i)
  let C : A → Matrix I I (Corner L hL) := fun a i j =>
    ⟨star (W i)*a*W j,(Subsemigroup.mem_corner_iff hL.isIdempotentElem).mpr
      ⟨by rw [←mul_assoc,←mul_assoc,hLs],by rw [mul_assoc,hWL]⟩⟩
  have hC (a : A) (i j : I) : (C a i j:A)=star (W i)*a*W j := rfl
  let Φ : A ≃⋆ₐ[ℂ] Matrix I I (Corner L hL) :=
    { toFun := C
      invFun := fun c => ∑ i, ∑ j, W i*(c i j:A)*star (W j)
      left_inv := fun a => reconstruct W hsum a
      right_inv := by
        intro c
        ext i j
        exact extract L W hgram (fun i j => (c i j:A))
          (fun i j => corner_left L hL (c i j)) (fun i j => corner_right L hL (c i j)) i j
      map_mul' := by
        intro a b
        ext i j
        change (C (a*b) i j:A)=((C a*C b) i j:A)
        rw [hC,Matrix.mul_apply,corner_coe_sum]
        simp only [corner_coe_mul,hC]
        exact coordinate_mul W hsum a b i j
      map_add' := by
        intro a b
        ext i j
        change star (W i)*(a+b)*W j=star (W i)*a*W j+star (W i)*b*W j
        rw [mul_add,add_mul]
      map_smul' := by
        intro c a
        ext i j
        change star (W i)*(c • a)*W j=c • (star (W i)*a*W j)
        rw [mul_smul_comm,smul_mul_assoc]
      map_star' := by
        intro a
        ext i j
        change star (W i)*star a*W j=star (star (W j)*a*W i)
        simp only [star_mul,star_star,mul_assoc] }
  exact ⟨Φ,hC,fun _ => rfl⟩

end SynchronousBinary.MatrixFrame
