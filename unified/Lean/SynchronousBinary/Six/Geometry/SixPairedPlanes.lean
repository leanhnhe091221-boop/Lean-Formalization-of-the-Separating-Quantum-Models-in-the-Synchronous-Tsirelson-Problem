import SynchronousBinary.Six.Analysis.SixBiasedPair
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt

/-! The two-by-two paired coordinates of the source construction. A finite
spectral level can be specified in an arbitrary coefficient algebra, via a
self-adjoint representation of its scalar diagonal. No commutation between
the diagonals used at *different* levels is imposed. -/
noncomputable section
namespace SynchronousBinary.Six
open Matrix
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

private theorem half_of_symmetry (S : A) (hS : IsSelfAdjoint S) (hs : S*S = 1) :
    IsStarProjection ((2:ℝ)⁻¹ • (1+S)) := by
  constructor
  · change ((2:ℝ)⁻¹ • (1+S))*((2:ℝ)⁻¹ • (1+S)) = _
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hs]
    module
  · exact (IsSelfAdjoint.all _).smul ((IsSelfAdjoint.one _).add hS)

/-- Inverting the biased-pair formula really gives two projections. -/
theorem projections_of_anticommutators (H C : A) (hH : IsSelfAdjoint H) (hC : IsSelfAdjoint C)
    (δ : ℝ) (hd : 0 ≤ δ) (h1 : δ < 1)
    (squares : H*H + C*C = (1+δ^2) • (1:A)) (anti : H*C+C*H = (2*δ) • (1:A)) :
    ∃ p q : A, IsStarProjection p ∧ IsStarProjection q ∧
      H = (p-q) + δ • (p+q-1) ∧ C = (p+q-1) + δ • (p-q) := by
  let P := (1+δ)⁻¹ • (C+H)
  let Q := (1-δ)⁻¹ • (C-H)
  have sp : IsSelfAdjoint P := (IsSelfAdjoint.all _).smul (hC.add hH)
  have sq' : IsSelfAdjoint Q := (IsSelfAdjoint.all _).smul (hC.sub hH)
  have d₀ : 1+δ ≠ 0 := by linarith
  have d₁ : 1-δ ≠ 0 := by linarith
  have powP : P*P = 1 := by
    have h : (C+H)*(C+H) = (1+δ)^2 • (1:A) := by
      calc _ = (H*H+C*C) + (H*C+C*H) := by noncomm_ring
           _ = _ := by rw [squares, anti]; module
    dsimp only [P]
    rw [smul_mul_assoc, mul_smul_comm, h, smul_smul, smul_smul, show
      (1+δ)⁻¹ * (1+δ)⁻¹ * (1+δ)^2 = 1 by field_simp, one_smul]
  have powQ : Q*Q = 1 := by
    have h : (C-H)*(C-H) = (1-δ)^2 • (1:A) := by
      calc _ = (H*H+C*C) - (H*C+C*H) := by noncomm_ring
           _ = _ := by rw [squares, anti]; module
    dsimp only [Q]
    rw [smul_mul_assoc, mul_smul_comm, h, smul_smul, smul_smul, show
      (1-δ)⁻¹ * (1-δ)⁻¹ * (1-δ)^2 = 1 by field_simp, one_smul]
  refine ⟨_, _, half_of_symmetry P sp powP, half_of_symmetry Q sq' powQ, ?_, ?_⟩ <;>
    dsimp only [P, Q] <;> match_scalars <;> field_simp <;> ring

def diag2 (a : A) : Matrix (Fin 2) (Fin 2) A := !![a, 0; 0, -a]
def off2 (b w : A) : Matrix (Fin 2) (Fin 2) A := !![b, w; w, -b]

/-- The level `x`, the diagonal correction `δ/x` and the paired edge weight in
the paper, followed by the actual projectors in the two-coordinate amplification. -/
theorem source_paired_plane {I : Type*} (F : (I → ℝ) →ₐ[ℝ] A) (sa : ∀ v, IsSelfAdjoint (F v))
    (x : I → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ < 1) (hx : ∀ i, δ ≤ x i) (hx₁ : ∀ i, x i ≤ 1) :
    let w := fun i => Real.sqrt ((1-(x i)^2)*(1-(δ/(x i))^2))
    let H := diag2 (F x)
    let C := off2 (F (fun i => δ/x i)) (F w)
    ∃ p q : Matrix (Fin 2) (Fin 2) A, IsStarProjection p ∧ IsStarProjection q ∧
      H = (p-q) + δ • (p+q-1) ∧ C = (p+q-1) + δ • (p-q) := by
  let z := fun i => δ/x i
  let w := fun i => Real.sqrt ((1-(x i)^2)*(1-(z i)^2))
  have Hstar : IsSelfAdjoint (diag2 (F x)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, Matrix.star_apply, (sa x).star_eq]
  have Cstar : IsSelfAdjoint (off2 (F z) (F w)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [off2, Matrix.star_apply, (sa z).star_eq, (sa w).star_eq]
  have hsum : F x*F x + (F z*F z + F w*F w) = (1+δ^2) • (1:A) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, ← Algebra.algebraMap_eq_smul_one,
      ← F.commutes]
    apply congrArg F
    funext i
    have hp := hδ.trans_le (hx i)
    have hz0 : 0 ≤ z i := div_nonneg hδ.le hp.le
    have hz1 : z i ≤ 1 := (div_le_one hp).mpr (hx i)
    have hw2 : w i*w i = (1-(x i)^2)*(1-(z i)^2) := Real.mul_self_sqrt
      (mul_nonneg (by nlinarith only [mul_nonneg (sub_nonneg.mpr (hx₁ i)) (by linarith : 0 ≤ 1+x i)])
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr hz1) (by linarith : 0 ≤ 1+z i)]))
    change x i*x i + (z i*z i + w i*w i) = 1+δ^2
    rw [hw2]
    dsimp only [z]
    field_simp
    ring
  have xz : F x*F z = δ • (1:A) := by
    rw [← map_mul, ← Algebra.algebraMap_eq_smul_one, ← F.commutes]
    apply congrArg F; funext i
    change x i*(δ/x i) = δ
    field_simp [(hδ.trans_le (hx i)).ne']
  have comm (u v : I → ℝ) : F u * F v = F v * F u := by rw [← map_mul, ← map_mul, mul_comm]
  apply projections_of_anticommutators _ _ Hstar Cstar δ hδ.le hδ₁
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [diag2, off2, hsum, comm w z]
    simpa only [add_comm (F w*F w) (F z*F z)] using hsum
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [diag2, off2, comm z x, xz, comm w x] <;> module

end SynchronousBinary.Six
