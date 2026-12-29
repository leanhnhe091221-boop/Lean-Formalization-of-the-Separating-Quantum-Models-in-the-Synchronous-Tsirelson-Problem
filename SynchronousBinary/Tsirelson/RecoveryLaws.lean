import SynchronousBinary.Tsirelson.RecoveryOverlap
import SynchronousBinary.SixSpectralCopy

/-! Copying spectral projections from the individual laws (6.2).
The argument uses the real polynomial functional calculus and faithfulness
only in the target algebra. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Recovery
open scoped ComplexOrder
open Finset

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
variable {τ : A →ₚ[ℂ] ℂ} {σ : B →ₚ[ℂ] ℂ} {x : A} {y : B}

/-- Equality of the individual bounded laws via all power moments. -/
def SameLaw (τ : A →ₚ[ℂ] ℂ) (σ : B →ₚ[ℂ] ℂ) (x : A) (y : B) : Prop :=
  ∀ k : ℕ, (σ (y^k)).re = (τ (x^k)).re

private def realMap (τ : A →ₚ[ℂ] ℂ) : A →ₗ[ℝ] ℝ :=
  Complex.reLm.comp (τ.toLinearMap.restrictScalars ℝ)

private theorem faithful_real (hf : ∀ a, σ (star a*a) = 0 → a = 0) :
    Six.FaithfulSquares (realMap σ) := by
  intro b hb he
  apply hf
  apply Complex.ext
  · rw [hb.star_eq, ← sq]
    exact he
  · exact (Complex.nonneg_iff.mp (σ.map_nonneg (star_mul_self_nonneg b))).2.symm

omit [StarOrderedRing A] in
theorem SameLaw.projection (h : SameLaw τ σ x y)
    (hf : ∀ a, σ (star a*a) = 0 → a = 0)
    (hx : IsStarProjection x) (hy : IsSelfAdjoint y) : IsStarProjection y := by
  have hm : Six.SameMoments (realMap τ) (realMap σ) x y := fun n => (h n).symm
  have he := hm.transfer_relation hy (faithful_real hf)
    (p := Polynomial.X ^ 2) (q := Polynomial.X) (by simp [sq,hx.isIdempotentElem.eq])
  exact ⟨show y * y = y by simpa [sq] using he,hy⟩

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {P : ι → A}

omit [PartialOrder A] [StarOrderedRing A] in
private def spectralHom (P : ι → A) (hp : ∀ i, IsStarProjection (P i))
    (hs : ∑ i, P i = 1) (ho : ∀ i j, i ≠ j → P i * P j = 0) :
    (ι → ℝ) →ₐ[ℝ] A where
  toFun a := ∑ i, a i • P i
  map_one' := by simp [hs]
  map_zero' := by simp
  map_add' a b := by simp [add_smul,sum_add_distrib]
  map_mul' a b := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum, sum_eq_single_of_mem i hi]
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, (hp i).isIdempotentElem.eq]
      rfl
    · intro j _ hj
      rw [smul_mul_assoc, mul_smul_comm, ho i j (Ne.symm hj), smul_zero, smul_zero]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one,Pi.smul_apply,Pi.one_apply,
      smul_eq_mul,mul_one,← smul_sum,hs]

omit [StarOrderedRing A] in
/-- The polynomial spectral copy of a finite simple list is a complete
projection-valued measure, with the same masses as in the source. -/
theorem SameLaw.spectral (h : SameLaw τ σ (spectralSum d P) y)
    (hf : ∀ a, σ (star a*a) = 0 → a = 0)
    (hy : IsSelfAdjoint y) (hd : Function.Injective d)
    (hp : ∀ i, IsStarProjection (P i)) (hs : ∑ i, P i = 1)
    (ho : ∀ i j, i ≠ j → P i * P j = 0) :
    ∃ Q : ι → B, (∀ i, IsStarProjection (Q i)) ∧ (∑ i, Q i) = 1 ∧
      (∀ i j, i ≠ j → Q i * Q j = 0) ∧
      (∀ i, (σ (Q i)).re = (τ (P i)).re) ∧ y = spectralSum d Q := by
  classical
  let F := spectralHom P hp hs ho
  have he : F d = spectralSum d P := by
    change (∑ i, d i • P i) = _
    simp only [spectralSum,Complex.coe_smul]
  have hm : Six.SameMoments (realMap τ) (realMap σ) (F d) y := by
    rw [he]
    exact fun n => (h n).symm
  obtain ⟨G,hG,hsa,htr,_⟩ := Six.exists_spectral_copy F d hd y hy
    (realMap τ) (realMap σ) (faithful_real hf) hm
  let E (i j : ι) : ℝ := if i = j then 1 else 0
  have heq (i : ι) : F (E i) = P i := by
    change ∑ j, E i j • P j = _
    simp [E,ite_smul]
  have hex (a : ι → ℝ) : (∑ i, a i • E i) = a := by
    funext j
    simp [Finset.sum_apply,E,mul_ite]
  refine ⟨fun i => G (E i),?_,?_,?_,?_,?_⟩
  · intro i
    refine ⟨?_, hsa _⟩
    change G (E i) * G (E i) = G (E i)
    rw [← map_mul]
    congr 1
    funext j
    by_cases e : i = j <;> simp [E,e]
  · rw [← map_sum]
    simpa using congrArg G (hex 1)
  · intro i j hij
    have hzero : E i * E j = 0 := by
      funext u
      by_cases hi : i = u
      · subst u
        simp [E,Ne.symm hij]
      · simp [E,hi]
    rw [← map_mul,hzero,map_zero]
  · intro i
    have hi := htr (E i)
    rw [heq i] at hi
    exact hi.symm
  · rw [← hG]
    simpa only [spectralSum,Complex.coe_smul,map_sum,map_smul] using
      (congrArg G (hex d)).symm

end SynchronousBinary.Tsirelson.Recovery
