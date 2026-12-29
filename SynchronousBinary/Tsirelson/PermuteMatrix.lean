import SynchronousBinary.Tsirelson.PermuteBlocks
import SynchronousBinary.Tsirelson.PermuteCofactor

/-! Permuting a pair of roots of a polynomial matrix by passing to
a one-parameter family of two-site blocks. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open Equiv Polynomial Matrix
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R S U : Type*} [CommRing R] [CommRing S] [CommRing U]
    {ι J : Type*} [DecidableEq ι] [Fintype ι] [Fintype J]

structure Axis (M : Matrix ι ι R) (a b : J → ι) (φ : R →+* U) where
  onto : Function.Surjective φ
  test : U →+* ℂ[X]
  p : J → U
  c : J → U
  diff : ∀ i, a i ≠ b i
  isolate : Isolated (fun i => test (p i))
  pair : ∀ i j k, j = a i ∨ j = b i → k ≠ a i → k ≠ b i → φ (M j k) = 0
  single : ∀ j, (∀ i, j ≠ a i ∧ j ≠ b i) → ∀ k, k ≠ j → φ (M j k) = 0
  tr : ∀ i, φ (M (a i) (a i)) + φ (M (b i) (b i)) = 2 * c i
  det : ∀ i, φ (M (a i) (a i)) * φ (M (b i) (b i)) -
    φ (M (a i) (b i)) * φ (M (b i) (a i)) = c i ^ 2 - p i

variable {M : Matrix ι ι R} {a b : J → ι} {φ : R →+* U}

section
variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]

omit [Fintype J] in
theorem Axis.square (E : Axis M a b φ) (N : Matrix ι ι A)
    (θ : U →+* A) (hθ : ∀ i j, θ (φ (M i j)) = N i j)
    (r : ι → A) (ψ : A →+* B)
    (hdiag : ψ.mapMatrix N = diagonal (fun i => ψ (r i)))
    (hsep : Function.Injective (fun i => ψ (r i)))
    (hroot : ∀ k, N.charpoly.eval (r k) = 0)
    (i : J) (k : ι) (hk : k = a i ∨ k = b i) :
    (r k - θ (E.c i))^2 = θ (E.p i) := by
  have hs : ∀ j l, j = a i ∨ j = b i → l ≠ a i → l ≠ b i → N j l = 0 := by
    intro j l hj ha hb
    rw [← hθ,E.pair i j l hj ha hb,map_zero]
  have hz : (r k - N (a i) (a i)) * (r k - N (b i) (b i)) =
      N (a i) (b i) * N (b i) (a i) := by
    rcases hk with rfl | rfl
    · exact pair_root N r ψ hdiag hsep hroot (E.diff i) hs
    · rw [mul_comm,mul_comm (N (a i) (b i))]
      exact pair_root N r ψ hdiag hsep hroot (E.diff i).symm
        (fun j l hj hb ha => hs j l hj.symm ha hb)
  have ht := congrArg θ (E.tr i)
  have hd := congrArg θ (E.det i)
  simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,hθ] at ht hd
  linear_combination hz + r k * ht - hd

end

variable [Algebra R S] [FaithfulSMul R S]
    [Finite (S ≃ₐ[R] S)] [Algebra.IsInvariant R S (S ≃ₐ[R] S)]
    [IsDomain U] [IsIntegrallyClosed U] [CharZero U]

theorem Axis.action (E : Axis M a b φ) (D : Ideal S) [D.IsPrime]
    (hle : RingHom.ker φ ≤ D.under R)
    (r : ι → S) (hsep : Function.Injective (fun i => Ideal.Quotient.mk D (r i)))
    (hclosed : ∀ σ : S ≃ₐ[R] S, ∀ i, ∃ j, σ (r i) = r j)
    (hdiag : (Ideal.Quotient.mk D).mapMatrix ((algebraMap R S).mapMatrix M) =
      diagonal (fun i => Ideal.Quotient.mk D (r i)))
    (hroot : ∀ k, ((algebraMap R S).mapMatrix M).charpoly.eval (r k) = 0) (i : J) :
    ∃ σ : S ≃ₐ[R] S, ∀ k, σ (r k) = r (swap (a i) (b i) k) := by
  let P := RingHom.ker φ
  have : P.IsPrime := RingHom.ker_isPrime φ
  let e := RingHom.quotientKerEquivOfSurjective E.onto
  have : IsIntegrallyClosed (R ⧸ P) := IsIntegrallyClosed.of_equiv e.symm
  have : CharZero (R ⧸ P) := RingHom.charZero e.toRingHom
  obtain ⟨Q,hQ,hprime,hover⟩ := prime_below P D hle
  let θ := (algebraMap (R ⧸ P) (S ⧸ Q)).comp e.symm.toRingHom
  let N := (Ideal.Quotient.mk Q).mapMatrix ((algebraMap R S).mapMatrix M)
  let s := fun k => Ideal.Quotient.mk Q (r k)
  let ψ := Ideal.Quotient.factor hQ
  have hθ : ∀ i j, θ (φ (M i j)) = N i j := by
    intro l j
    change algebraMap (R ⧸ P) (S ⧸ Q) (e.symm (φ (M l j))) = _
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply E.onto]
    rfl
  have hr : ∀ k, N.charpoly.eval (s k) = 0 := by
    intro k
    simp only [N,s,RingHom.mapMatrix_apply,charpoly_map,eval_map_apply]
    simpa only [RingHom.mapMatrix_apply,charpoly_map,map_zero] using
      congrArg (Ideal.Quotient.mk Q) (hroot k)
  have hd : ψ.mapMatrix N = diagonal (fun i => ψ (s i)) := hdiag
  have hj : Function.Injective (fun k => ψ (s k)) := hsep
  apply lift_blocks P D Q hQ r hsep hclosed a b E.diff
    (fun j => e.symm (E.p j)) (fun j => e.symm (E.c j))
    (E.test.comp e.toRingHom) _ _ _ i
  · change Isolated (fun j => E.test (e (e.symm (E.p j))))
    simp_rw [e.apply_symm_apply]
    exact E.isolate
  · intro j k hk
    exact E.square N θ hθ s ψ hd hj hr j k hk
  · intro k hk
    refine ⟨e.symm (φ (M k k)),?_⟩
    change s k = θ (φ (M k k))
    rw [hθ]
    exact single_root N s ψ hd hj hr fun j hj' => by
      rw [← hθ,E.single k hk j hj',map_zero]

end SynchronousBinary.Tsirelson.Permute
