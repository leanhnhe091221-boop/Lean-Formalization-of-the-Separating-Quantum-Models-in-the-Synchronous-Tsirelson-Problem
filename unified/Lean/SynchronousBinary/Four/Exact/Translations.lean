import SynchronousBinary.Four.Exact.Pencil
import SynchronousBinary.Four.Approximation.FourGenericWeights
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Translating algebraically independent weights

For the remark after Proposition 4.3 we use a field-theoretic proof.
A simultaneous integer translation of an algebraically independent tuple
extends to an automorphism of ℂ. No compatibility with the star operation
is needed: only subspace incidence and linear maps will be transported.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open MvPolynomial

private def translateVariables (ι : Type) (n : ℕ) :
    MvPolynomial ι ℚ ≃ₐ[ℚ] MvPolynomial ι ℚ :=
  AlgEquiv.ofAlgHom (aeval (fun i => X i + (n : MvPolynomial ι ℚ)))
    (aeval (fun i => X i - (n : MvPolynomial ι ℚ)))
    (by ext i; simp) (by ext i; simp)

private lemma translateVariables_X {ι : Type} (n : ℕ) (i : ι) :
    translateVariables ι n (X i) = (X i : MvPolynomial ι ℚ) + (n : MvPolynomial ι ℚ) := by
  change aeval (R := ℚ) (fun i => X i + (n : MvPolynomial ι ℚ)) (X i) = _
  rw [aeval_X]

lemma translate_independent {ι : Type} {c : ι → ℂ}
    (hc : AlgebraicIndependent ℚ c) (n : ℕ) :
    ∃ τ : ℂ ≃+* ℂ, ∀ i, τ (c i) = c i + n := by
  obtain ⟨t,ht,hb⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndepOn ℚ id (Set.range c) from hc.coe_range)
  let R := Algebra.adjoin ℚ (Set.range (Subtype.val : t → ℂ))
  have : IsAlgClosure R ℂ := ⟨inferInstance, hb.isAlgebraic⟩
  let e : MvPolynomial t ℚ ≃ₐ[ℚ] R := hb.1.aevalEquiv
  let ρ : R ≃+* R := ((e.symm.trans (translateVariables t n)).trans e).toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ ρ, ?_⟩
  intro i
  let j : t := ⟨c i, ht (Set.mem_range_self i)⟩
  have hj : algebraMap R ℂ (e (X j)) = c i := by
    rw [show algebraMap R ℂ (e (X j)) = aeval (Subtype.val : t → ℂ) (X j : MvPolynomial t ℚ)
      from hb.1.algebraMap_aevalEquiv _]
    exact aeval_X _ _
  have he : ρ (e (X j)) = e (X j) + n := by
    change e (translateVariables t n (e.symm (e (X j)))) = _
    rw [AlgEquiv.symm_apply_apply, translateVariables_X, map_add, map_natCast]
  rw [← hj, IsAlgClosure.equivOfEquiv_algebraMap, he, map_add, map_natCast]

lemma independent_complexWeights {a : Fin 6 → ℝ} (ha : AlgebraicIndependent ℚ a) :
    AlgebraicIndependent ℚ (complexWeights a) := by
  let f : ℝ →ₐ[ℚ] ℂ := { Complex.ofRealHom with commutes' := by intro q; simp }
  exact ha.map (f := f) f.injective.injOn

end SynchronousBinary.FourExact
