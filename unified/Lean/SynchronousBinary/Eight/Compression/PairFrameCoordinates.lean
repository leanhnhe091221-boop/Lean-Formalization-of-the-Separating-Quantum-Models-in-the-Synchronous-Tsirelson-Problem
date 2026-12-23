import SynchronousBinary.Eight.Compression.FrameScalarColumns
import SynchronousBinary.Eight.Clocks.ClockScalarPlanes

/-! Removing a partial-isometry column factor and identifying the first clock
pair in an actual matrix frame. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.MatrixFrame
open ProjectionCorner
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [Fintype I] [DecidableEq I]

theorem column_range_outer (L H V : A) (hHL : H*L=H) (hHH : star H*H=L)
    (a b : ℂ) :
    (a • (H*star H)+b • (V*(H*star H)))*
        star (a • (H*star H)+b • (V*(H*star H)))=
      (a • H+b • (V*H))*star (a • H+b • (V*H)) := by
  let C := a • H+b • (V*H)
  have hf : a • (H*star H)+b • (V*(H*star H))=C*star H := by
    simp [C,add_mul,smul_mul_assoc,mul_assoc]
  have hCL : C*L=C := by
    simp [C,add_mul,smul_mul_assoc,mul_assoc,hHL]
  rw [hf,star_mul,star_star]
  calc
    _ = C*(star H*H)*star C := by noncomm_ring
    _ = C*star C := by rw [hHH,hCL]

theorem frame_clock_pair (L : A) (hL : IsStarProjection L) (W : I ⊕ I → A)
    (hgram : ∀ i j, star (W i)*W j=if i=j then L else 0)
    (Φ : A ≃⋆ₐ[ℂ] Matrix (I ⊕ I) (I ⊕ I) (Corner L hL))
    (hΦ : ∀ a i j, (Φ a i j:A)=star (W i)*a*W j) (x : I → ℝ) :
    Φ (∑ i, (ClockScalar.c (x i) • W (.inl i)+ClockScalar.s (x i) • W (.inr i))*
      star (ClockScalar.c (x i) • W (.inl i)+ClockScalar.s (x i) • W (.inr i)))=
      (fun i j => ClockScalar.p x (Equiv.refl I) i j • (1:Corner L hL)) ∧
    Φ (∑ i, (ClockScalar.s (x i) • W (.inl i)+ClockScalar.c (x i) • W (.inr i))*
      star (ClockScalar.s (x i) • W (.inl i)+ClockScalar.c (x i) • W (.inr i)))=
      (fun i j => ClockScalar.q x (Equiv.refl I) i j • (1:Corner L hL)) := by
  constructor
  · simpa only [ClockScalar.star_c,ClockScalar.star_s,ClockScalar.p,pow_two,mul_comm] using
      frame_scalar_columns L hL W hgram Φ hΦ
        (fun i => ClockScalar.c (x i)) (fun i => ClockScalar.s (x i))
  · simpa only [ClockScalar.star_c,ClockScalar.star_s,ClockScalar.q,pow_two,mul_comm] using
      frame_scalar_columns L hL W hgram Φ hΦ
        (fun i => ClockScalar.s (x i)) (fun i => ClockScalar.c (x i))

end SynchronousBinary.MatrixFrame
