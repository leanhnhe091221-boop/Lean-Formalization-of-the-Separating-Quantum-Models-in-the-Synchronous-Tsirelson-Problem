import SynchronousBinary.Tsirelson.AppendixBRoots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! Appendix B.3. All roots are accounted for, including multiplicity.
This certifies the finite test for the entire coefficient box. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB

def realK (u : Inputs) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => (K u i j).real

theorem charpoly_roots (u : Inputs) (h : ∀ i, shifted u (u.t i) = 0) :
    (realK u).charpoly.roots = Finset.univ.val.map u.t := by
  symm
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset
      (Multiset.Nodup.map (u.roots_strictMono).injective Finset.univ.nodup)).mpr
    intro r hr
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hr
    apply (Polynomial.mem_roots (realK u).charpoly_monic.ne_zero).mpr
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
    have he : (realK u - Matrix.scalar _ (u.t i)).det = 0 := by
      convert h i using 1
      unfold shifted
      congr 1
    rw [← neg_sub,Matrix.det_neg,he,mul_zero]
  · apply (Polynomial.card_roots' _).trans
    simp

theorem simple_spectrum (u : Inputs) (h : ∀ i, shifted u (u.t i) = 0) :
    (realK u).charpoly.roots.Nodup := by
  rw [charpoly_roots u h]
  exact Multiset.Nodup.map (u.roots_strictMono).injective Finset.univ.nodup

/-- The finite numerical test of B.3, including the quantifier over
the six upper-triangular coefficients. -/
theorem finite_sign_test (c : Fin 6 → ℝ)
    (hc : ∀ i, |c i * scale - centralMid i| ≤ (centralRadius : ℝ)) :
    ∃ u : Inputs, u.c = c ∧ StrictMono u.t ∧
      (realK u).charpoly.roots = Finset.univ.val.map u.t ∧
      (realK u).charpoly.roots.Nodup ∧
      ∀ i, (mixed i).eval u < -(67 / 1000) ∧
        |-(mixed i).eval u - (printedMid i : ℝ) / scale| < 1 / 10^6 := by
  let v : Inputs := ⟨c,fun i => (Val.center (rootMid i) rootRadius).real,hc,
    fun i => (Val.center (rootMid i) rootRadius).bound⟩
  obtain ⟨u,hu,h⟩ := roots_exist v
  exact ⟨u,hu,u.roots_strictMono,charpoly_roots u h,simple_spectrum u h,
    fun i => ⟨mixed_negative u i,mixed_estimate u i⟩⟩

end SynchronousBinary.Tsirelson.AppendixB
