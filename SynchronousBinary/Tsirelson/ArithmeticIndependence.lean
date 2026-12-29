import SynchronousBinary.Tsirelson.ArithmeticBase
import Mathlib.RingTheory.PowerBasis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Preservation of linear independence by a single polynomial minor on
the specialization line. A common scalar may absorb all denominators. -/

set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Polynomial Filter

theorem eventually_nonzero (p : ℚ[X]) (hp : p ≠ 0) :
    ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) ≠ 0 := by
  obtain ⟨M,hM⟩ := p.roots.toFinset.finite_toSet.bddAbove
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℚ)).eventually (eventually_gt_atTop M)]
    with n h
  intro hz
  exact (not_le.mpr h) (hM (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hz)))

variable {J : Type*} [Fintype J] [DecidableEq J] {D : ℕ}

theorem independent_minor (A : Matrix J (Fin D) ℚ[X]) (η : J → Fin D)
    (hA : (A.submatrix id η).det ≠ 0) :
    ∀ᶠ n : ℕ in atTop, LinearIndependent ℚ (fun j i => (A j i).eval (n : ℚ)) := by
  filter_upwards [eventually_nonzero _ hA] with n hn
  let M := (A.submatrix id η).map (evalRingHom (n : ℚ))
  have hM : M.det ≠ 0 := by
    change ((evalRingHom (n : ℚ)).mapMatrix (A.submatrix id η)).det ≠ 0
    rw [← RingHom.map_det]
    exact hn
  have h := Matrix.linearIndependent_rows_of_det_ne_zero hM
  apply Fintype.linearIndependent_iff.mpr
  intro b hb j
  apply Fintype.linearIndependent_iff.mp h b _ j
  ext i
  have h' := congrFun hb (η i)
  simpa [M,Matrix.row,Finset.sum_apply] using h'

/-- Coordinates of a family with respect to a single root of a polynomial
of degree D. Denominators may be cleared before forming the chosen minor. -/
def PowerData (D : ℕ) (x : ℕ → ℂ) (v : ℕ → J → ℂ) : Prop :=
  ∃ (A : Matrix J (Fin D) ℚ[X]) (η : J → Fin D) (L : ℕ → ℂ),
    (A.submatrix id η).det ≠ 0 ∧
    ∀ᶠ n in atTop, ∀ j,
      L n * v n j = ∑ i : Fin D, ((A j i).eval (n : ℚ) : ℚ) • (x n) ^ (i : ℕ)

theorem PowerData.independent {x : ℕ → ℂ} {v : ℕ → J → ℂ} (h : PowerData D x v) :
    ∀ᶠ n in atTop, ∀ p : ℚ[X], p.Monic → Irreducible p → p.natDegree = D →
      aeval (x n) p = 0 → LinearIndependent ℚ (v n) := by
  obtain ⟨A,η,L,hdet,he⟩ := h
  filter_upwards [independent_minor A η hdet,he] with n ha hn
  intro p hp hi hd hr
  have hpow : LinearIndependent ℚ (fun i : Fin D => x n ^ (i : ℕ)) := by
    have heq := minpoly.eq_of_irreducible_of_monic hi hr hp
    rw [← hd,heq]
    exact linearIndependent_pow _
  apply Fintype.linearIndependent_iff.mpr
  intro b hb j
  apply Fintype.linearIndependent_iff.mp ha b _ j
  let w := fun i : Fin D => ∑ j, b j * (A j i).eval (n : ℚ)
  have hw : ∑ i : Fin D, w i • x n ^ (i : ℕ) = 0 := by
    simp only [w,Finset.sum_smul,mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum,← hn]
    simp only [Algebra.smul_def] at hb ⊢
    calc
      _ = L n * (∑ j, algebraMap ℚ ℂ (b j) * v n j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ = 0 := by rw [hb,mul_zero]
  ext i
  simpa [w,Finset.sum_apply] using Fintype.linearIndependent_iff.mp hpow w hw i

end SynchronousBinary.Tsirelson.Word
