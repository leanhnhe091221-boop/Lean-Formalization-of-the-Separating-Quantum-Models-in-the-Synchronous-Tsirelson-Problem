import SynchronousBinary.Eight.Clocks.ClockReturnColumns
import SynchronousBinary.Eight.Compression.PairFrameCoordinates
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The endpoint range identity removes return holonomy from every shifted
clock column outer product in the actual cyclic frame. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.ClockDynamics
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem orbit_column_outer (n : ℕ) (U L V : A) (hL : IsStarProjection L)
    (hUi : star U*U=1) (hUf : U*star U=1) (a b : ℝ) :
    let Q := U^n*L*star (U^n)
    (a • Q+b • (V*Q))*star (a • Q+b • (V*Q))=
      (a • (U^n*L)+b • (V*(U^n*L)))*star (a • (U^n*L)+b • (V*(U^n*L))) := by
  have hi : star (U^n)*U^n=1 := Unitary.star_mul_self_of_mem
    ((unitary A).pow_mem (Unitary.mem_iff.mpr ⟨hUi,hUf⟩) n)
  have hHL : (U^n*L)*L=U^n*L := by rw [mul_assoc,hL.isIdempotentElem.eq]
  have hHH : star (U^n*L)*(U^n*L)=L := by
    rw [star_mul,hL.isSelfAdjoint.star_eq]
    calc
      _=L*(star (U^n)*U^n)*L := by noncomm_ring
      _=L := by rw [hi,mul_one,hL.isIdempotentElem.eq]
  have hr : (U^n*L)*star (U^n*L)=U^n*L*star (U^n) := by
    rw [star_mul,hL.isSelfAdjoint.star_eq,←mul_assoc,hHL]
  simpa only [hr,Complex.coe_smul] using
    MatrixFrame.column_range_outer L (U^n*L) V hHL hHH (a:ℂ) (b:ℂ)

theorem shifted_orbit_columns (k : ℕ) (U L V₀ V₁ : A) (hL : IsStarProjection L)
    (hUi : star U*U=1) (hUf : U*star U=1) (hV : V₀*U=V₁)
    (hQ : ∀ i : Fin (k+1), IsStarProjection (U^(i:ℕ)*L*star (U^(i:ℕ))))
    (hreturn : U^(k+1)*L*star (U^(k+1))=L)
    (x : Fin (k+1) → ℝ) (hx0 : x 0=1) (i : Fin (k+1)) :
    let Q := U^(i:ℕ)*L*star (U^(i:ℕ))
    let H := fun j : Fin (k+1) => U^(j:ℕ)*L
    let t := x (finRotate (k+1) i)
    (Real.sqrt ((1+t)/2) • Q+Real.sqrt ((1-t)/2) • (V₁*Q))*
      star (Real.sqrt ((1+t)/2) • Q+Real.sqrt ((1-t)/2) • (V₁*Q))=
      (Real.sqrt ((1+t)/2) • H i+Real.sqrt ((1-t)/2) • (V₀*H (finRotate (k+1) i)))*
      star (Real.sqrt ((1+t)/2) • H i+Real.sqrt ((1-t)/2) • (V₀*H (finRotate (k+1) i))) ∧
    (Real.sqrt ((1-t)/2) • Q+Real.sqrt ((1+t)/2) • (V₁*Q))*
      star (Real.sqrt ((1-t)/2) • Q+Real.sqrt ((1+t)/2) • (V₁*Q))=
      (Real.sqrt ((1-t)/2) • H i+Real.sqrt ((1+t)/2) • (V₀*H (finRotate (k+1) i)))*
      star (Real.sqrt ((1-t)/2) • H i+Real.sqrt ((1+t)/2) • (V₀*H (finRotate (k+1) i))) := by
  dsimp only
  by_cases he : i=Fin.last k
  · subst i
    rw [finRotate_last,hx0]
    simp only [Fin.val_last,Fin.val_zero]
    obtain ⟨hp,hq⟩ := endpoint_return_columns k U L V₀ V₁ (hQ (Fin.last k)) hV hreturn
    constructor
    · rw [hp]
      norm_num
      rw [hL.isSelfAdjoint.star_eq]
      simpa only [←mul_assoc] using congrArg (fun t : A => U^k*t*(star U)^k) hL.isIdempotentElem.eq.symm
    · rw [hq]
      norm_num
      rw [hL.isSelfAdjoint.star_eq]
      simpa only [←mul_assoc] using congrArg (fun t : A => V₀*t*star V₀) hL.isIdempotentElem.eq.symm
  · have hrot := coe_finRotate_of_ne_last he
    have hcol : V₁*(U^(i:ℕ)*L)=V₀*(U^((finRotate (k+1) i:Fin (k+1)):ℕ)*L) := by
      rw [hrot,←hV,pow_succ']
      noncomm_ring
    constructor <;> rw [orbit_column_outer (i:ℕ) U L V₁ hL hUi hUf,hcol]

theorem shifted_orbit_columns_of_neZero (k : ℕ) [NeZero k] (U L V₀ V₁ : A) (hL : IsStarProjection L)
    (hUi : star U*U=1) (hUf : U*star U=1) (hV : V₀*U=V₁)
    (hQ : ∀ i : Fin k, IsStarProjection (U^(i:ℕ)*L*star (U^(i:ℕ))))
    (hreturn : U^k*L*star (U^k)=L)
    (x : Fin k → ℝ) (hx0 : x 0=1) (i : Fin k) :
    let Q := U^(i:ℕ)*L*star (U^(i:ℕ))
    let H := fun j : Fin k => U^(j:ℕ)*L
    let t := x (finRotate k i)
    (Real.sqrt ((1+t)/2) • Q+Real.sqrt ((1-t)/2) • (V₁*Q))*
      star (Real.sqrt ((1+t)/2) • Q+Real.sqrt ((1-t)/2) • (V₁*Q))=
      (Real.sqrt ((1+t)/2) • H i+Real.sqrt ((1-t)/2) • (V₀*H (finRotate k i)))*
      star (Real.sqrt ((1+t)/2) • H i+Real.sqrt ((1-t)/2) • (V₀*H (finRotate k i))) ∧
    (Real.sqrt ((1-t)/2) • Q+Real.sqrt ((1+t)/2) • (V₁*Q))*
      star (Real.sqrt ((1-t)/2) • Q+Real.sqrt ((1+t)/2) • (V₁*Q))=
      (Real.sqrt ((1-t)/2) • H i+Real.sqrt ((1+t)/2) • (V₀*H (finRotate k i)))*
      star (Real.sqrt ((1-t)/2) • H i+Real.sqrt ((1+t)/2) • (V₀*H (finRotate k i))) := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k => exact shifted_orbit_columns k U L V₀ V₁ hL hUi hUf hV hQ hreturn x hx0 i

end SynchronousBinary.ClockDynamics
