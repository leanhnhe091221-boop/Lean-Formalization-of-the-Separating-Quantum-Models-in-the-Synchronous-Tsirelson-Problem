import SynchronousBinary.Tsirelson.PermuteBranch
import SynchronousBinary.Tsirelson.PermuteSpecialization
import SynchronousBinary.Tsirelson.GaloisAxisBlock
import SynchronousBinary.Tsirelson.GaloisAxisSquare

/-! Lifting the independent sign changes of a family of two-site
discriminants to the Galois action before specialization. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open Equiv Polynomial
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Finite (S ≃ₐ[R] S)] [Algebra.IsInvariant R S (S ≃ₐ[R] S)]
    {ι J : Type*} [DecidableEq ι] [Fintype J]

omit [DecidableEq ι] in
theorem residue_injective (D Q : Ideal S) (hle : Q ≤ D)
    (r : ι → S) (hsep : Function.Injective (fun i => Ideal.Quotient.mk D (r i))) :
    Function.Injective (fun i => Ideal.Quotient.mk Q (r i)) := by
  intro i j hij
  exact hsep (congrArg (Ideal.Quotient.factor hle) hij)

theorem lift_blocks (P : Ideal R) [P.IsPrime] [IsIntegrallyClosed (R ⧸ P)] [CharZero (R ⧸ P)]
    (D Q : Ideal S) [Q.IsPrime] [Q.LiesOver P] (hle : Q ≤ D)
    (r : ι → S) (hsep : Function.Injective (fun i => Ideal.Quotient.mk D (r i)))
    (hclosed : ∀ σ : S ≃ₐ[R] S, ∀ i, ∃ j, σ (r i) = r j)
    (a b : J → ι) (hab : ∀ i, a i ≠ b i) (p c : J → R ⧸ P)
    (φ : R ⧸ P →+* ℂ[X]) (hd : Isolated (fun i => φ (p i)))
    (hsq : ∀ i k, k = a i ∨ k = b i →
      (Ideal.Quotient.mk Q (r k) - algebraMap (R ⧸ P) (S ⧸ Q) (c i))^2 =
        algebraMap (R ⧸ P) (S ⧸ Q) (p i))
    (hfix : ∀ k, (∀ i, k ≠ a i ∧ k ≠ b i) →
      ∃ t : R ⧸ P, Ideal.Quotient.mk Q (r k) = algebraMap (R ⧸ P) (S ⧸ Q) t)
    (i : J) : ∃ σ : S ≃ₐ[R] S, ∀ k, σ (r k) = r (swap (a i) (b i) k) := by
  let K := FractionRing (R ⧸ P)
  let L := FractionRing (S ⧸ Q)
  let _ := FractionRing.liftAlgebra (R ⧸ P) L
  have : Normal K L := Ideal.IsFractionRing.normal (S ≃ₐ[R] S) P Q K L
  have : IsGalois K L := {}
  have : FiniteDimensional K L :=
    Ideal.IsFractionRing.finite_of_isInvariant (S ≃ₐ[R] S) P Q K L
  let e := fun k => algebraMap (S ⧸ Q) L (Ideal.Quotient.mk Q (r k))
  have he : Function.Injective e :=
    (IsFractionRing.injective (S ⧸ Q) L).comp (residue_injective D Q hle r hsep)
  apply lift_permutation P Q K L D hle r hsep hclosed
  apply block_flip a b (algebraMap (R ⧸ P) K ∘ p) (algebraMap (R ⧸ P) K ∘ c) e he hab _ _ _ i
  · intro j k hk
    simp only [e,Function.comp_apply,← IsScalarTower.algebraMap_apply]
    simpa only [map_pow,map_sub,← IsScalarTower.algebraMap_apply] using
      congrArg (algebraMap (S ⧸ Q) L) (hsq j k hk)
  · intro k hk
    obtain ⟨t,ht⟩ := hfix k hk
    refine ⟨algebraMap (R ⧸ P) K t,?_⟩
    unfold e
    rw [ht,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  · exact hd.specialized K φ p

end SynchronousBinary.Tsirelson.Permute
