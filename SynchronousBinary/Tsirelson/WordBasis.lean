import SynchronousBinary.Tsirelson.Rigid
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed

/-! §9.2. A rotating real orthogonal basis has zero diagonal velocity.
For an off-diagonal matrix unit the first-order contribution of both
rotations to the paired bilinear form therefore vanishes. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Word
open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
variable {n : ℕ}

abbrev RealPair (n : ℕ) := Rigid.Mat n →ₗ[ℝ] Rigid.Mat n →ₗ[ℝ] ℝ

theorem pair_hasDerivAt (B : RealPair n) {X Y : ℝ → Rigid.Mat n} {V W : Rigid.Mat n}
    {s : ℝ} (hx : HasDerivAt X V s) (hy : HasDerivAt Y W s) :
    HasDerivAt (fun t => B (X t) (Y t)) (B V (Y s) + B (X s) W) s := by
  let C : Rigid.Mat n →ₗ[ℝ] Rigid.Mat n →L[ℝ] ℝ := {
    toFun := fun x => (B x).toContinuousLinearMap
    map_add' := by intro u v; ext w; simp
    map_smul' := by intro a v; ext w; simp }
  exact (C.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hx).clm_apply hy

private theorem transpose_derivative {U : ℝ → Rigid.Mat n} {V : Rigid.Mat n} {s : ℝ}
    (h : HasDerivAt U V s) : HasDerivAt (fun t => (U t)ᵀ) Vᵀ s :=
  (transposeLinearEquiv (Rigid.Site n) (Rigid.Site n) ℝ ℝ).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s h

theorem rotation_diagonal (U : ℝ → Rigid.Mat n) (hU : U 0 = 1)
    (ho : ∀ᶠ t in 𝓝 (0:ℝ), (U t)ᵀ * U t = 1)
    (hd : DifferentiableAt ℝ U 0) (i : Rigid.Site n) : deriv U 0 i i = 0 := by
  have h := (transpose_derivative hd.hasDerivAt).fun_mul hd.hasDerivAt
  have h' := (hasDerivAt_const (0:ℝ) (1 : Rigid.Mat n)).congr_of_eventuallyEq ho
  have he := congrArg (fun A : Rigid.Mat n => A i i) (h.unique h')
  simp only [hU,transpose_one,Matrix.one_mul,Matrix.mul_one,Matrix.add_apply,
    transpose_apply,Matrix.zero_apply] at he
  exact add_self_eq_zero.mp he


theorem unit_conjugation_derivative (U : ℝ → Rigid.Mat n) (hU : U 0 = 1)
    (hd : DifferentiableAt ℝ U 0) (X : Rigid.Mat n) :
    HasDerivAt (fun t => U t * X * (U t)ᵀ)
      (deriv U 0 * X + X * (deriv U 0)ᵀ) 0 := by
  have h := (hd.hasDerivAt.mul_const X).fun_mul (transpose_derivative hd.hasDerivAt)
  simpa only [hU,transpose_one,Matrix.mul_one,Matrix.one_mul] using! h

theorem rotation_zero_local (B : RealPair n) (U : ℝ → Rigid.Mat n) (a b : Rigid.Site n)
    {c d : ℝ} (h₁ : ∀ X, B (single a b 1) X = c * X b a)
    (h₂ : ∀ X, B X (single b a 1) = d * X a b) (hU : U 0 = 1)
    (ho : ∀ᶠ t in 𝓝 (0:ℝ), (U t)ᵀ * U t = 1) (hd : DifferentiableAt ℝ U 0) :
    HasDerivAt (fun t => B (U t * single a b 1 * (U t)ᵀ)
      (U t * single b a 1 * (U t)ᵀ)) 0 0 := by
  have h := pair_hasDerivAt B (unit_conjugation_derivative U hU hd (single a b 1))
    (unit_conjugation_derivative U hU hd (single b a 1))
  simpa only [hU,transpose_one,Matrix.one_mul,Matrix.mul_one,h₁,h₂,Matrix.add_apply,
    Matrix.mul_single_apply_same,Matrix.single_mul_apply_same,Matrix.transpose_apply,
    rotation_diagonal U hU ho hd,mul_zero,zero_mul,add_zero] using! h

theorem rotation_zero (B : RealPair n) (U : ℝ → Rigid.Mat n) (a b : Rigid.Site n)
    {c d : ℝ} (h₁ : ∀ X, B (single a b 1) X = c * X b a)
    (h₂ : ∀ X, B X (single b a 1) = d * X a b) (hU : U 0 = 1)
    (ho : ∀ t, (U t)ᵀ * U t = 1) (hd : DifferentiableAt ℝ U 0) :
    HasDerivAt (fun t => B (U t * single a b 1 * (U t)ᵀ)
      (U t * single b a 1 * (U t)ᵀ)) 0 0 :=
  rotation_zero_local B U a b h₁ h₂ hU (.of_forall ho) hd


theorem rotation_affine_local (B B' : RealPair n) (U : ℝ → Rigid.Mat n) (a b : Rigid.Site n)
    {c d : ℝ} (h₁ : ∀ X, B (single a b 1) X = c * X b a)
    (h₂ : ∀ X, B X (single b a 1) = d * X a b) (hU : U 0 = 1)
    (ho : ∀ᶠ t in 𝓝 (0:ℝ), (U t)ᵀ * U t = 1) (hd : DifferentiableAt ℝ U 0) :
    HasDerivAt (fun t => (B + t • B') (U t * single a b 1 * (U t)ᵀ)
      (U t * single b a 1 * (U t)ᵀ)) (B' (single a b 1) (single b a 1)) 0 := by
  have h := rotation_zero_local B U a b h₁ h₂ hU ho hd
  have h' := pair_hasDerivAt B' (unit_conjugation_derivative U hU hd (single a b 1))
    (unit_conjugation_derivative U hU hd (single b a 1))
  simpa only [Pi.add_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hU,
    transpose_one,Matrix.one_mul,Matrix.mul_one,one_mul,zero_mul,add_zero,zero_add] using!
    HasDerivAt.add h ((hasDerivAt_id' (0:ℝ)).fun_mul h')

theorem rotation_affine (B B' : RealPair n) (U : ℝ → Rigid.Mat n) (a b : Rigid.Site n)
    {c d : ℝ} (h₁ : ∀ X, B (single a b 1) X = c * X b a)
    (h₂ : ∀ X, B X (single b a 1) = d * X a b) (hU : U 0 = 1)
    (ho : ∀ t, (U t)ᵀ * U t = 1) (hd : DifferentiableAt ℝ U 0) :
    HasDerivAt (fun t => (B + t • B') (U t * single a b 1 * (U t)ᵀ)
      (U t * single b a 1 * (U t)ᵀ)) (B' (single a b 1) (single b a 1)) 0 :=
  rotation_affine_local B B' U a b h₁ h₂ hU (.of_forall ho) hd

end SynchronousBinary.Tsirelson.Word

