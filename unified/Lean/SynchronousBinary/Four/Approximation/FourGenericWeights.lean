import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finsupp.Encodable

/-! The Baire-category choice of real algebraically independent weights. -/
noncomputable section
namespace SynchronousBinary.FourGraded
open Set Filter Topology

theorem rational_polynomial_nonzero_dense {ι : Type*} [Finite ι]
    (p : MvPolynomial ι ℚ) (hp : p ≠ 0) :
    Dense {x : ι → ℝ | MvPolynomial.aeval x p ≠ 0} := by
  classical
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨s,hs,hsub⟩ := isOpen_pi_iff'.mp hU x hx
  by_contra h
  have hz : ∀ y ∈ U, MvPolynomial.aeval y p=0 := by
    intro y hy
    by_contra hy'
    exact h ⟨y,hy,hy'⟩
  have he : MvPolynomial.map (algebraMap ℚ ℝ) p=0 := by
    apply MvPolynomial.funext_set s
      (fun i => infinite_of_mem_nhds (x i) ((hs i).1.mem_nhds (hs i).2))
    intro y hy
    simpa only [MvPolynomial.eval_map,← MvPolynomial.aeval_def,map_zero] using hz y (hsub hy)
  apply hp
  exact (MvPolynomial.map_injective _ (algebraMap ℚ ℝ).injective) (by simpa using he)

theorem rational_polynomial_nonzero_open {ι : Type*} (p : MvPolynomial ι ℚ) :
    IsOpen {x : ι → ℝ | MvPolynomial.aeval x p ≠ 0} := by
  have h := (MvPolynomial.map (algebraMap ℚ ℝ) p).continuous_eval
  have h' : Continuous (fun x : ι → ℝ => MvPolynomial.aeval x p) := by
    simpa only [MvPolynomial.eval_map,← MvPolynomial.aeval_def] using h
  exact isOpen_ne_fun h' continuous_const

theorem algebraically_independent_real_dense (n : ℕ) :
    Dense {a : Fin n → ℝ | AlgebraicIndependent ℚ a} := by
  have : Countable (MvPolynomial (Fin n) ℚ) :=
    Countable.of_equiv _ AddMonoidAlgebra.coeffEquiv.symm
  let f : {p : MvPolynomial (Fin n) ℚ // p ≠ 0} → Set (Fin n → ℝ) :=
    fun p => {a | MvPolynomial.aeval a p.val ≠ 0}
  have hd : Dense (⋂ p, f p) := dense_iInter_of_isOpen
    (fun p => rational_polynomial_nonzero_open p.val)
    (fun p => rational_polynomial_nonzero_dense p.val p.property)
  apply hd.mono
  intro a ha
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hne
  exact (mem_iInter.mp ha ⟨p,hne⟩) hp

theorem exists_generic_weights_in_open {U : Set (Fin 6 → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ a ∈ U, AlgebraicIndependent ℚ a :=
  (algebraically_independent_real_dense 6).inter_open_nonempty U hU hne

end SynchronousBinary.FourGraded
