import SynchronousBinary.Matrix.Projections.MatrixFrameEquiv

/-! Scalar center descends to the actual corner under the constructed matrix
identification; it is not assumed for the corner. -/
noncomputable section
namespace SynchronousBinary.MatrixFrame
open ProjectionCorner
variable {A I : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable [Fintype I] [DecidableEq I] [Nonempty I]

theorem corner_scalar_center
    (hfactor : ∀ z : A, (∀ a : A, Commute z a) → ∃ c : ℂ, z=c • (1:A))
    (L : A) (hL : IsStarProjection L) (Φ : A ≃⋆ₐ[ℂ] Matrix I I (Corner L hL)) :
    ∀ z : Corner L hL, (∀ a : Corner L hL, Commute z a) →
      ∃ c : ℂ, z=c • (1:Corner L hL) := by
  intro z hz
  let Z := Φ.symm (Matrix.diagonal (fun _ : I => z))
  have hZ (a : A) : Commute Z a := by
    apply Φ.injective
    change Φ (Z*a)=Φ (a*Z)
    rw [map_mul,map_mul]
    have he : Φ Z=Matrix.diagonal (fun _ : I => z) := Φ.apply_symm_apply _
    rw [he]
    ext i j
    simp only [Matrix.diagonal_mul,Matrix.mul_diagonal]
    exact congrArg Subtype.val (hz (Φ a i j)).eq
  obtain ⟨c,hc⟩ := hfactor Z hZ
  refine ⟨c,?_⟩
  have he := congrArg Φ hc
  change Φ (Φ.symm (Matrix.diagonal (fun _ : I => z)))=Φ (c • 1) at he
  rw [Φ.apply_symm_apply,map_smul,map_one] at he
  obtain ⟨i⟩ := ‹Nonempty I›
  have hd := congrFun (congrFun he i) i
  simpa only [Matrix.diagonal_apply_eq,Matrix.smul_apply,Matrix.one_apply_eq] using hd

end SynchronousBinary.MatrixFrame
