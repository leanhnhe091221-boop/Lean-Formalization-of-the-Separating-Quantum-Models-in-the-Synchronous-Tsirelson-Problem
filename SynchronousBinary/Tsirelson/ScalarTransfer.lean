import SynchronousBinary.Tsirelson.ScalarClassification
import SynchronousBinary.Tsirelson.WordShiftRepeat

/-! ## Transfer on projections and on minimizing faces -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open _root_.SynchronousBinary.Tsirelson.Word
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open Finset
set_option synthInstance.maxHeartbeats 180000
variable {I J : Type} [Fintype I] [Fintype J] {C : Model → Prop}

def blockScore {A : Type*} [Ring A] [Algebra ℝ A] (τ : A →ₗ[ℝ] ℝ) (P : Matrix I I A)
    (M R : I → I → ℝ) (f : I → ℝ) : ℝ :=
  ∑ i, (f i * τ (P i i) + ∑ j, (M i j * τ (P i i * P j j) + R i j * τ (P i j * P j i)))

def FaceTransfer (C : Model → Prop) (c : I → ℝ) (H η r : ℝ)
    [Fintype (Lower c H)] [Fintype (TopWord c H)] (M R : I → I → ℝ) (S : Set I) : Prop :=
  ∀ N : Model, C N → ∀ F : Frame c H η N.A, 0 < N.real F.e → ∀ ℓ : I → ℝ,
    ∃ f : I → ℝ, (∀ i ∈ S, f i = ℓ i) ∧
      ∃ (D : MatrixState flatU) (G : Frame c H η D.A), D.real G.e = r ∧
        cornerScore D.real (G.W r) M R f ≤ cornerScore ((N.real F.p)⁻¹ • N.real) (F.W r) M R f

def Transfer (C : Model → Prop) (η : ℝ) (M R : I → I → ℝ) : Prop :=
  ∀ N : Model, C N → ∀ P : Matrix I I N.A, Solution N η P → ∀ ℓ : I → ℝ,
    ∃ (D : MatrixState U) (Q : Matrix I I D.A), Solution (ofMatrix D) η Q ∧
      blockScore D.real Q M R ℓ ≤ blockScore N.real P M R ℓ

theorem blockScore_column {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, τ (a*b) = τ (b*a)) (V : I → A)
    (M R : I → I → ℝ) (f : I → ℝ) :
    blockScore τ (blocks V) M R f = cornerScore τ V M R f := by
  simp only [blockScore,cornerScore,fun i j => (trace_moments τ cyc V i j).2.2]
  rfl

theorem matrix_score_corner (D : MatrixState flatU) (e : D.A) (he : IsStarProjection e)
    (hp : 0 < D.real e) (P : Matrix I I D.A) (p : IsStarProjection P)
    (support : ∀ i j, e * P i j * e = P i j) {η : ℝ} (hs : (∑ i, P i i) = η • e)
    (M R : I → I → ℝ) (ℓ : I → ℝ) :
    ∃ (T : MatrixState U) (Q : Matrix I I T.A), Solution (ofMatrix T) η Q ∧
      blockScore T.real Q M R ℓ = blockScore ((D.real e)⁻¹ • D.real) P M R ℓ := by
  obtain ⟨L⟩ := D.corner flatU_atTop e he hp
  obtain ⟨P',p',s',eq⟩ := L.projection P p support hs
  obtain ⟨T,Q,q,s,a,b⟩ := L.D.transfer P' p' s'
  let σ := (D.real e)⁻¹ • D.real
  have tr (x) : σ (L.incl x) = L.D.real x :=
    L.normalized (w:=(D.real e)⁻¹) he rfl (inv_mul_cancel₀ hp.ne') x
  refine ⟨T,Q,⟨q,s⟩,?_⟩
  change blockScore T.real Q M R ℓ = blockScore σ P M R ℓ
  simp only [blockScore,a,b,← tr,map_mul L.incl,eq]

end SynchronousBinary.Tsirelson.ScalarTrace
