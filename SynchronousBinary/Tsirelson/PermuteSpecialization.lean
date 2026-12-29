import SynchronousBinary.Tsirelson.Permute
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Ideal.GoingUp

/-! Algebraic specialization of a labeled root permutation. Instead of
continuing roots round a complex loop, keep one prime over the common
diagonal specialization. A prime over each block family can be chosen
under that prime. Every permutation in the residue field at that prime
lifts to the generic action, with the same labels. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open Equiv
open scoped Pointwise
set_option maxHeartbeats 900000

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {ι : Type*}

section
variable [Finite (S ≃ₐ[R] S)] [Algebra.IsInvariant R S (S ≃ₐ[R] S)]

theorem prime_below [FaithfulSMul R S] (P : Ideal R) [P.IsPrime]
    (D : Ideal S) [D.IsPrime] (hle : P ≤ D.under R) :
    ∃ Q : Ideal S, Q ≤ D ∧ Q.IsPrime ∧ Q.LiesOver P := by
  have := Algebra.IsInvariant.isIntegral R S (S ≃ₐ[R] S)
  obtain ⟨Q,hQ,hQP⟩ := (inferInstance : Nonempty (P.primesOver S)).some
  have : Q.IsPrime := hQ
  obtain ⟨E,hQE,hE,hEQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (D.under R) Q
    (hQP.over.symm.trans_le hle)
  obtain ⟨σ,hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq R S (S ≃ₐ[R] S) E D hEQ
  refine ⟨σ • Q,?_,hQ.smul σ,hQP.smul σ⟩
  rw [hσ]
  exact Ideal.map_mono hQE

variable (P : Ideal R) (Q : Ideal S) [Q.IsPrime] [Q.LiesOver P]
  (K L : Type*) [Field K] [Field L]
  [Algebra (R ⧸ P) K] [Algebra (S ⧸ Q) L] [Algebra (R ⧸ P) L]
  [IsScalarTower (R ⧸ P) (S ⧸ Q) L] [Algebra K L] [IsScalarTower (R ⧸ P) K L]
  [IsFractionRing (R ⧸ P) K] [IsFractionRing (S ⧸ Q) L]

include P Q K L in
theorem lift_permutation (D : Ideal S) (hle : Q ≤ D)
    (r : ι → S) (hsep : Function.Injective (fun i => Ideal.Quotient.mk D (r i)))
    (hclosed : ∀ σ : S ≃ₐ[R] S, ∀ i, ∃ j, σ (r i) = r j) (π : Perm ι)
    (hπ : ∃ σ : L ≃ₐ[K] L, ∀ i,
      σ (algebraMap (S ⧸ Q) L (Ideal.Quotient.mk Q (r i))) =
        algebraMap (S ⧸ Q) L (Ideal.Quotient.mk Q (r (π i)))) :
    ∃ σ : S ≃ₐ[R] S, ∀ i, σ (r i) = r (π i) := by
  obtain ⟨σ,hσ⟩ := hπ
  obtain ⟨g,rfl⟩ := IsFractionRing.stabilizerHom_surjective (S ≃ₐ[R] S) P Q K L σ
  refine ⟨g.val,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hclosed g.val i
  have hw := hσ i
  rw [IsFractionRing.stabilizerHom_apply_apply_mk] at hw
  have hw' := IsFractionRing.injective (S ⧸ Q) L hw
  change Ideal.Quotient.mk Q (g.val (r i)) = _ at hw'
  rw [hj] at hw'
  have he : j = π i := hsep (congrArg (Ideal.Quotient.factor hle) hw')
  rw [hj,he]

end

section
variable {K L : Type*} [Field K] [Field L] [Algebra R K] [Algebra S L]
  [IsFractionRing R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [IsScalarTower R S L] [IsIntegralClosure S R L] [FiniteDimensional K L] [IsGalois K L]
  [IsDomain R] [IsDomain S] [IsIntegrallyClosed R]

include R S K L in
theorem integral_action :
    Finite (S ≃ₐ[R] S) ∧ Algebra.IsInvariant R S (S ≃ₐ[R] S) := by
  have := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  exact ⟨Finite.of_surjective _ (galRestrict R K L S).surjective,
    Algebra.isInvariant_of_isGalois' R K L S⟩

include R S K L in
omit [IsIntegrallyClosed R] in
theorem generic_action (r : ι → S)
    (h : ∀ π : Perm ι, ∃ σ : S ≃ₐ[R] S, ∀ i, σ (r i) = r (π i)) :
    Full K (fun i => algebraMap S L (r i)) := by
  have := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  intro π
  obtain ⟨σ,hσ⟩ := h π
  refine ⟨(galRestrict R K L S).symm σ,fun i => ?_⟩
  rw [galRestrict_symm_algebraMap_apply,hσ]

end

end SynchronousBinary.Tsirelson.Permute
