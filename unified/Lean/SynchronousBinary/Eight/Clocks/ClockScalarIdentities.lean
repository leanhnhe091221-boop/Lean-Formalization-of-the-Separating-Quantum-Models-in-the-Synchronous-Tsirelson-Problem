import SynchronousBinary.Eight.Clocks.ClockScalarData
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Projection

/-! Complete scalar-clock identities, including the actual endpoint projection. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockScalar
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem endpoint_spectral (x : I → ℝ) (hi : Function.Injective x) (i₀ : I)
    (h₀ : x i₀=1) :
    endpoint i₀=Matrix.diagonal (fun j => if Y x j j=1 then 1 else 0) := by
  have he (j : I) : (x j:ℂ)=1 ↔ j=i₀ := by
    rw [← Complex.ofReal_one,Complex.ofReal_inj,←h₀,hi.eq_iff]
  ext i j
  cases i <;> cases j <;> simp [endpoint,Y,Matrix.diagonal,he] <;> split_ifs <;> simp_all

theorem J_range (x : I → ℝ) (π : I ≃ I) :
    J x π*(J x π).conjTranspose=q x π := by
  simpa [q] using J_diagonal x π (fun _ => 1)

/-- Lemma clock-data, for any finite predecessor permutation and distinct
normalized levels satisfying the paper's recurrence. No projection, containment,
or trace identity is assumed. -/
theorem scalar_clock_identities (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ)
    (hr : 1<r) (hx : ∀ i, 0<x i) (hx1 : ∀ i, x i≤1) (hi : Function.Injective x)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0))
    (i₀ : I) (h₀ : x i₀=1) :
    IsStarProjection (p x (Equiv.refl I)) ∧ IsStarProjection (q x (Equiv.refl I)) ∧
    IsStarProjection (p x π) ∧ IsStarProjection (q x π) ∧
    IsStarProjection (B e) ∧ IsStarProjection (Z x π e i₀) ∧
    (J x π).conjTranspose*J x π=1 ∧ J x π*(J x π).conjTranspose=q x π ∧
    endpoint i₀=Matrix.diagonal (fun j => if Y x j j=1 then 1 else 0) ∧
    p x (Equiv.refl I)-q x (Equiv.refl I)=A x (Equiv.refl I)-Y x ∧
    p x π-q x π=A x π-Y x ∧
    A x π=(2:ℂ) • A x (Equiv.refl I)-(r:ℂ) • B e ∧
    Z x π e i₀≤q x π ∧ trace (B e*Z x π e i₀)=trace (B e*q x π) ∧
    trace (Z x π e i₀)=trace (B e)+1/(2*Fintype.card I:ℂ) ∧
    trace (Z x π e i₀*(A x π+Y x))=trace (B e*A x π)+1/(2*Fintype.card I:ℂ) := by
  have hx0 := fun i => (hx i).le
  have hz := Z_projection x π e hx0 hx1 i₀ h₀ (endpoint_digit x π e r hr hx1 hrec i₀ h₀)
  have hq := q_projection x π hx0 hx1
  exact ⟨p_projection x _ hx0 hx1,q_projection x _ hx0 hx1,p_projection x π hx0 hx1,hq,
    B_projection e,hz,J_isometry x π hx0 hx1,J_range x π,endpoint_spectral x hi i₀ h₀,
    difference x _ hx0 hx1,difference x π hx0 hx1,recurrence x π e r hrec,
    (hz.le_iff_mul_eq_right hq).mpr (qZ x π e hx0 hx1 i₀ h₀),congrArg trace (BZ x π e i₀),
    trace_Z x π e hx0 hx1 i₀,trace_Z_levels x π e hx0 hx1 i₀ h₀⟩

end SynchronousBinary.ClockScalar
