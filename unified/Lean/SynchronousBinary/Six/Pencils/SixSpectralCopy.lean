import SynchronousBinary.Six.Pencils.SixPencilPolynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Data.Real.Star

/-! Reconstruct a finite spectral resolution from its moments against a faithful
trace. A resolution is given as a real algebra homomorphism on the diagonal
algebra. This also permits coinciding eigenvalues in subsequent pencils. -/
noncomputable section
namespace SynchronousBinary.Six
open Polynomial
open scoped Polynomial

variable {I A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]

/-- The real trace detects squares of self-adjoint elements. -/
def FaithfulSquares [Star B] (σ : B →ₗ[ℝ] ℝ) : Prop :=
  ∀ x : B, IsSelfAdjoint x → σ (x^2) = 0 → x = 0

theorem aeval_diagonal (F : (I → ℝ) →ₐ[ℝ] A) (v : I → ℝ) (p : ℝ[X]) :
    aeval (F v) p = F (fun i => p.eval (v i)) := by
  rw [aeval_algHom_apply]
  congr 1
  funext i
  exact (aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : I => ℝ) i) v p).symm.trans
    rfl

variable [StarRing B] [StarModule ℝ B]

theorem selfAdjoint_aeval_real {d : B} (hd : IsSelfAdjoint d) (p : ℝ[X]) :
    IsSelfAdjoint (aeval d p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (IsSelfAdjoint.all a).smul (hd.pow n)

theorem SameMoments.transfer_relation {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ} {d : A} {d' : B}
    (h : SameMoments τ σ d d') (hd' : IsSelfAdjoint d') (hf : FaithfulSquares σ)
    {p q : ℝ[X]} (he : aeval d p = aeval d q) : aeval d' p = aeval d' q := by
  apply sub_eq_zero.mp
  apply hf _ ((selfAdjoint_aeval_real hd' p).sub (selfAdjoint_aeval_real hd' q))
  have hr := h.polynomial ((p-q)^2)
  simpa only [map_pow, map_sub, he, sub_self, zero_pow (by decide : 2 ≠ 0), map_zero] using hr.symm

/-- Lagrange interpolation copies the *whole* diagonal algebra to the target,
not just the individual spectral multiplicities of a direction. -/
theorem exists_spectral_copy [Fintype I] (F : (I → ℝ) →ₐ[ℝ] A) (v : I → ℝ)
    (hv : Function.Injective v) (d' : B) (hd' : IsSelfAdjoint d')
    (τ : A →ₗ[ℝ] ℝ) (σ : B →ₗ[ℝ] ℝ) (hf : FaithfulSquares σ)
    (h : SameMoments τ σ (F v) d') :
    ∃ G : (I → ℝ) →ₐ[ℝ] B, G v = d' ∧ (∀ a, IsSelfAdjoint (G a)) ∧
      (∀ a, τ (F a) = σ (G a)) ∧
      ∀ a, ∃ p : ℝ[X], aeval (F v) p = F a ∧ aeval d' p = G a := by
  classical
  let l := Lagrange.interpolate Finset.univ v
  have ev (a : I → ℝ) : aeval (F v) (l a) = F a := by
    rw [aeval_diagonal]
    congr 1
    exact funext fun i => Lagrange.eval_interpolate_at_node a hv.injOn (Finset.mem_univ i)
  let G : (I → ℝ) →ₐ[ℝ] B := {
    toFun := fun a => aeval d' (l a)
    map_zero' := by simp
    map_one' := by
      rw [← (aeval (R := ℝ) d').map_one]
      apply h.transfer_relation hd' hf
      simp [ev]
    map_add' := fun a b => by simp
    map_mul' := fun a b => by
      rw [← map_mul]
      apply h.transfer_relation hd' hf
      simp only [ev, map_mul]
    commutes' := fun r => by
      rw [← aeval_C (x := d')]
      apply h.transfer_relation hd' hf
      rw [ev, aeval_C, AlgHom.commutes] }
  refine ⟨G, ?_, fun a => selfAdjoint_aeval_real hd' (l a), ?_, fun a => ⟨l a, ev a, rfl⟩⟩
  · change aeval d' (l v) = d'
    nth_rw 2 [← aeval_X (R := ℝ) d']
    exact h.transfer_relation hd' hf ((ev v).trans (aeval_X _).symm)
  · intro a
    rw [← ev a]
    exact h.polynomial (l a)

end SynchronousBinary.Six
