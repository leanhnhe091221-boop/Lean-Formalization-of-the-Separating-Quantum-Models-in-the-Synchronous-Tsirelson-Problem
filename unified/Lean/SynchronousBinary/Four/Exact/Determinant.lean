import SynchronousBinary.Four.Exact.Transport

/-!
# The determinant test in Proposition 4.3

Use the invertible member D₁ to identify the two spaces of (4.8).
The determinant of D₁⁻¹D_c is polynomial in the six coordinates and is
normalized to one at the all-ones tuple.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The trace pairing for (4.2), with the source of (4.8) expressed in
its quotient coordinates. -/
lemma boundary_trace_pairing {U Z : System V} (F : arrows U Z) (A : End ℂ V) :
    (∑ i, LinearMap.trace ℂ (U i) (((arrowsEquiv U Z F) i).comp (boundary U Z A i))) =
      LinearMap.trace ℂ V ((∑ i, F.val i) * A) := by
  rw [Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let G := ((F.val i).codRestrict (U i) (F.property.1 i)).comp A
  exact LinearMap.trace_comp_comm' (U i).subtype G

private lemma determinant_polynomial
    (T : (Fin 6 → ℂ) →ₗ[ℂ] End ℂ V) :
    ∃ p : MvPolynomial (Fin 6) ℂ, ∀ c, eval c p = LinearMap.det (T c) := by
  let b := Module.finBasis ℂ V
  let e := Pi.basisFun ℂ (Fin 6)
  let M := (LinearMap.toMatrix b b).toLinearMap.comp T
  let A : Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) (MvPolynomial (Fin 6) ℂ) :=
    fun i j => ∑ k, X k * C (M (e k) i j)
  refine ⟨A.det, fun c => ?_⟩
  have hs : ∑ k, c k • M (e k) = M c := by
    have hr : ∑ k, c k • e k = c := e.sum_repr c
    rw [← congrArg M hr, map_sum]
    simp only [map_smul]
  have he : (eval c).mapMatrix A = M c := by
    rw [← hs, RingHom.mapMatrix_apply]
    ext i j
    change eval c (A i j) = _
    simp only [A, map_sum, map_mul, eval_X, eval_C,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [RingHom.map_det,he]
  exact LinearMap.det_toMatrix b (T c)

/-- Invertibility is equivalent to avoiding the zero set of a single
nonzero determinant polynomial. -/
theorem Stable.pencil_polynomial {U : System V} (hu : Stable U) (hs : slope U < 2)
    (σ : Equiv.Perm (Fin 4)) :
    ∃ p : MvPolynomial (Fin 6) ℂ, p ≠ 0 ∧ eval 1 p = 1 ∧
      ∀ c, Good c U (U ∘ σ) ↔ eval c p ≠ 0 := by
  let Z := U ∘ σ
  let D := pencil U Z
  let e := LinearEquiv.ofBijective (D 1) (pencil_bijective (hu.good_one hs σ))
  let T : (Fin 6 → ℂ) →ₗ[ℂ] End ℂ (arrows U Z) :=
    (LinearMap.compRight ℂ e.symm.toLinearMap).comp D
  have hone : T 1 = 1 := LinearMap.ext fun x => e.symm_apply_apply x
  obtain ⟨p,hp⟩ := determinant_polynomial T
  have hval : eval 1 p = 1 := by rw [hp,hone,map_one]
  refine ⟨p, fun hz => one_ne_zero (hval.symm.trans (by rw [hz,map_zero])), hval, ?_⟩
  intro c
  rw [hp, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, ker_eq_bot]
  exact (e.symm.injective.of_comp_iff (D c)).symm

/-- Both parts of the system in the remark after Proposition 4.3 fix
the identity uniquely. -/
theorem Stable.normalized_solution {U : System V} (hu : Stable U) (A : End ℂ V)
    (hA : boundary U U A = 0) (ht : LinearMap.trace ℂ V A = (finrank ℂ V : ℂ)) :
    A = 1 := by
  obtain ⟨c,hc⟩ := hu.scalar (mem_ker_boundary.mp (mem_ker.mpr hA))
  change A = c • (1 : End ℂ V) at hc
  have hd : (finrank ℂ V : ℂ) ≠ 0 := by
    have h : 0 < finrank ℂ V := by
      have h' := hu.pos
      unfold dimC at h'
      exact_mod_cast h'
    exact Nat.cast_ne_zero.mpr h.ne'
  rw [hc,map_smul,smul_eq_mul,LinearMap.trace_one] at ht
  have he : c = 1 := mul_right_cancel₀ hd (ht.trans (one_mul _).symm)
  rw [hc,he,one_smul]

end SynchronousBinary.FourExact
