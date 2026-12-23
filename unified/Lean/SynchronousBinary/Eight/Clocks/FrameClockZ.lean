import SynchronousBinary.Eight.Compression.FramePermutedColumns
import SynchronousBinary.Matrix.Projections.MatrixFrameDiagonal

/-! Exact coordinates of the digit-selected shifted columns and the vertical
endpoint term, with the paper's J B J* + endpoint expression. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.MatrixFrame
open ProjectionCorner
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [Fintype I] [DecidableEq I]

theorem frame_clock_Z (L : A) (hL : IsStarProjection L) (W : I ⊕ I → A)
    (hgram : ∀ i j, star (W i)*W j=if i=j then L else 0)
    (Φ : A ≃⋆ₐ[ℂ] Matrix (I ⊕ I) (I ⊕ I) (Corner L hL))
    (hΦ : ∀ a i j, (Φ a i j:A)=star (W i)*a*W j)
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (i₀ : I) :
    Φ ((∑ j, if e (π j) then
      (ClockScalar.s (x j) • W (.inl (π j))+ClockScalar.c (x j) • W (.inr j))*
      star (ClockScalar.s (x j) • W (.inl (π j))+ClockScalar.c (x j) • W (.inr j)) else 0)+
      W (.inr i₀)*star (W (.inr i₀)))=
      (fun i j => ClockScalar.Z x π e i₀ i j • (1:Corner L hL)) := by
  let a : I → ℂ := fun j => if e (π j) then ClockScalar.s (x j) else 0
  let b : I → ℂ := fun j => if e (π j) then ClockScalar.c (x j) else 0
  have hm : (∑ j, if e (π j) then
      (ClockScalar.s (x j) • W (.inl (π j))+ClockScalar.c (x j) • W (.inr j))*
      star (ClockScalar.s (x j) • W (.inl (π j))+ClockScalar.c (x j) • W (.inr j)) else 0)=
      ∑ j, (a j • W (.inl (π j))+b j • W (.inr j))*
        star (a j • W (.inl (π j))+b j • W (.inr j)) := by
    apply Finset.sum_congr rfl
    intro j _
    cases he : e (π j) <;> simp [a,b,he]
  have hp : ClockScalar.plane π (fun j => a j*star (a j)) (fun j => a j*star (b j))
      (fun j => b j*star (a j)) (fun j => b j*star (b j))=
      ClockScalar.J x π*Matrix.diagonal (fun j => ClockScalar.digit (e j))*(ClockScalar.J x π).conjTranspose := by
    rw [ClockScalar.J_diagonal]
    congr 1 <;> funext j <;> cases he : e (π j) <;>
      simp [a,b,he,ClockScalar.digit,pow_two,mul_comm]
  have hcolumns := frame_permuted_scalar_columns L hL W hgram Φ hΦ π a b
  rw [hp] at hcolumns
  have hpoint := frame_diagonal L hL W hgram Φ hΦ
    (fun j : I ⊕ I => if j=Sum.inr i₀ then (1:ℂ) else 0)
  simp only [ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hpoint
  rw [map_add,hm,hcolumns,hpoint]
  ext i j
  by_cases hij : i=j
  · subst j
    simp [ClockScalar.Z,ClockScalar.endpoint,Matrix.diagonal,add_smul,ite_smul]
  · simp [ClockScalar.Z,ClockScalar.endpoint,Matrix.diagonal,hij,add_smul,ite_smul]

end SynchronousBinary.MatrixFrame
