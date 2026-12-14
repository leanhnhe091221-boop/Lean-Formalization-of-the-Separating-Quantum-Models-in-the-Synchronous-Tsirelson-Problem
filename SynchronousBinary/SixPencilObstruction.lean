import SynchronousBinary.SixPencilReconstruction
import SynchronousBinary.NonapproximableProjectionFamily
import SynchronousBinary.BinaryProjectionPOVM
import SynchronousBinary.VonNeumannAmplification
import Mathlib.Algebra.Algebra.Spectrum.Pi

/-! An unconditional obstruction for three-operator pencils (the proposition at the
end of `reconstruct.tex`). The target quantifies over dimensions, ultrafilters
extending `atTop`, and a *single* triple in the concrete matrix tracial ultraproduct.
The unital source is an actual finite von Neumann algebra with faithful normal trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six
open MatrixAnalysis Filter MatrixSpectral HilbertMatrix
open scoped ComplexOrder

/-- The concrete realization of the tracial matrix quotient, with its ultratrace. -/
def MatrixPencilRealizable {A : Type*} [Ring A] [Algebra ℝ A]
    (τ : A →ₗ[ℝ] ℝ) (a b c : A) : Prop :=
  ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ atTop ∧
    ∃ x y z : MatrixFiniteOperatorAlgebra d hd U,
      IsSelfAdjoint x ∧ IsSelfAdjoint y ∧ IsSelfAdjoint z ∧
      PencilLaws τ (realPartTrace (matrixFinitePositiveTrace d hd U).toLinearMap) a b c x y z

/-- Matrix realizability of all pencil moments yields genuine approximating finite
matrix POVMs, not just scalar arrays satisfying positivity constraints. -/
theorem column_pencil_forces_approximation {I A : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ρ : A →ₚ[ℂ] ℂ) (hρ : ρ 1 = 1) (htr : ∀ a b, ρ (a*b) = ρ (b*a))
    (S : I → A) (hp : ∀ i, 0 ≤ S i) (hs : ∑ i, S i = 1)
    (h : MatrixPencilRealizable (ampTrace ρ) (diagHom (leftD (labels (I ⊕ I))))
      (diagHom (rightD (labels (I ⊕ I)))) (columnProjection S)) :
    MatrixPOVMApproximable (fun i j => (ρ (S i*S j)).re) := by
  obtain ⟨d, hd, U, hU, x, y, z, hx, hy, hz, hxyz⟩ := h
  obtain ⟨hzP, hz0, T, hT, hsum, hcorner, hm⟩ := reconstruct_povm_from_pencil ρ hρ htr S hp hs
    (matrixFinitePositiveTrace d hd U) (matrixFiniteTrace_mul_comm d hd U)
    (fun t => (matrixFiniteTrace_faithful d hd U t).mp) x y z hx hy hz hxyz
  have ha := matrixFinite_corner_povm_moments_approximable d hd U hU z hzP hz0 T hT hsum hcorner
  exact (funext (fun i => funext (hm i))) ▸ ha

/-- One underlying model for all three directions of a pencil. -/
structure FiniteModel where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  algebra : VonNeumannAlgebra H
  trace : algebra.toStarSubalgebra →ₚ[ℂ] ℂ
  normalized : trace 1 = 1
  cyclic : ∀ x y, trace (x*y) = trace (y*x)
  faithful : ∀ x, trace (star x*x) = 0 → x = 0
  normal : VonNeumannProjection.NormalOnPositive algebra trace
  finite : ∀ v : algebra.toStarSubalgebra, star v*v = 1 → v*star v = 1

attribute [instance] FiniteModel.normed FiniteModel.inner FiniteModel.complete

theorem represent_amp {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype J] [DecidableEq J] [Nonempty J]
    (N : VonNeumannAlgebra H) (ρ : N.toStarSubalgebra →ₚ[ℂ] ℂ) (h1 : ρ 1 = 1)
    (htr : ∀ a b, ρ (a*b) = ρ (b*a)) :
    ∃ (M : FiniteModel) (φ : Matrix J J N.toStarSubalgebra →⋆ₐ[ℂ] M.algebra.toStarSubalgebra),
      ∀ a, (M.trace (φ a)).re = ampTrace ρ a := by
  let Φ := amplificationEquiv (I := J) N
  let T := representedTrace Φ ρ
  have ht := representedTrace_properties Φ ρ h1 htr
  let σ : (amplification (I := J) N).toStarSubalgebra →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀ (((Fintype.card J : ℂ)⁻¹) • T.toLinearMap) (by
      intro a ha
      change 0 ≤ (Fintype.card J : ℂ)⁻¹ * T a
      exact mul_nonneg (by positivity) (T.map_nonneg ha))
  have hσ : σ 1 = 1 := by
    change (Fintype.card J : ℂ)⁻¹ * T 1 = 1
    rw [ht.1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hσtr (a b) : σ (a*b) = σ (b*a) := congrArg ((Fintype.card J : ℂ)⁻¹ * ·) (ht.2 a b)
  obtain ⟨M, ν, π, hn, hcy, hf, hno, _, hfin, hπ, _, _⟩ :=
    TracialGNS.exists_normal_finite_vonNeumann_extension σ hσtr
  let m : FiniteModel := { H := σ.GNS, algebra := M, trace := ν, normalized := hn.trans hσ,
                           cyclic := hcy, faithful := hf, normal := hno, finite := hfin }
  refine ⟨m, π.comp Φ.toStarAlgHom, fun a => ?_⟩
  change (ν (π (Φ a))).re = (Fintype.card J : ℝ)⁻¹ * (∑ k, ρ (a k k)).re
  rw [hπ]
  change ((Fintype.card J : ℂ)⁻¹ * T (Φ a)).re = _
  rw [representedTrace_map]
  simp [← Complex.ofReal_natCast, ← Complex.ofReal_inv]

private theorem finite_diagonal_spectrum {J B : Type*} [Fintype J] [Ring B] [Algebra ℝ B]
    (F : (J → ℝ) →ₐ[ℝ] B) (v : J → ℝ) : (spectrum ℝ (F v)).Finite := by
  apply Set.Finite.subset _ (AlgHom.spectrum_apply_subset F v)
  rw [Pi.spectrum_eq]
  apply Set.finite_iUnion
  intro i
  exact (Set.finite_singleton (v i)).subset (fun z hz => by
    by_contra hne
    exact hz (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)))

private theorem represented_diagonal_nonneg {A B J : Type*} [Fintype J] [DecidableEq J]
    [CStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : Matrix J J A →⋆ₐ[ℂ] B) (v : J → ℝ) (hv : ∀ i, 0 ≤ v i) : 0 ≤ φ (diagHom v) := by
  let t := fun i => Real.sqrt (v i)
  let T := diagHom (A := A) t
  have hs : star T = T := by
    ext i j
    change star (Matrix.diagonal (fun k => algebraMap ℝ A (t k)) j i) =
      Matrix.diagonal (fun k => algebraMap ℝ A (t k)) i j
    by_cases h : i = j
    · subst j; simp [Algebra.algebraMap_eq_smul_one]
    · simp [Matrix.diagonal, h, Ne.symm h]
  have ht : t*t = v := funext fun i => Real.mul_self_sqrt (hv i)
  have he : star (φ T)*φ T = φ (diagHom v) := by
    rw [← map_star, hs, ← map_mul, ← map_mul, ht]
  rw [← he]
  exact star_mul_self_nonneg _

/-- There is an explicit type of witness for which **no** matrix tracial
ultraproduct realizes all directions at once. This does not by itself assert
that the witness is encoded by six binary measurements. -/
theorem exists_obstructed_pencil : ∃ M : FiniteModel, ∃ a b c : M.algebra.toStarSubalgebra,
    0 ≤ a ∧ 0 ≤ b ∧ a*b = 0 ∧ (spectrum ℝ a).Finite ∧ (spectrum ℝ b).Finite ∧
    IsStarProjection c ∧ ¬ MatrixPencilRealizable (realPartTrace M.trace.toLinearMap) a b c := by
  classical
  obtain ⟨n, hn, m, ⟨r⟩, hbad⟩ := exists_nonapproximable_finite_normal_family
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let I := Fin n × Bool
  let S := binaryProjectionEffects r.projections (Fintype.card (Fin n) : ℝ)⁻¹
  have hp : ∀ i, 0 ≤ S i := binaryProjectionEffects_nonneg r.projections r.isProjection _
    (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (Fin n))))
  have hsum := binaryProjectionEffects_sum r.projections
  let x := labels (I ⊕ I)
  obtain ⟨M, φ, hφ⟩ := represent_amp (J := I ⊕ I) r.algebra r.trace r.normalized r.cyclic
  let F := diagHom (J := I ⊕ I) (A := r.algebra.toStarSubalgebra)
  let G := (φ.toAlgHom.restrictScalars ℝ).comp F
  let a := F (leftD x)
  let b := F (rightD x)
  let c := columnProjection S
  have hpos (k) : 0 ≤ x k := by dsimp [x, labels]; positivity
  have leftpos (k) : 0 ≤ leftD x k := by cases k <;> simp [leftD, hpos]
  have rightpos (k) : 0 ≤ rightD x k := by cases k <;> simp [rightD, hpos]
  have hprod : leftD x * rightD x = 0 := by ext k; cases k <;> simp [leftD, rightD]
  refine ⟨M, φ a, φ b, φ c, represented_diagonal_nonneg φ _ leftpos,
    represented_diagonal_nonneg φ _ rightpos, ?_, finite_diagonal_spectrum G _,
    finite_diagonal_spectrum G _, (columnProjection_proj S hp hsum).map φ, ?_⟩
  · change G (leftD x) * G (rightD x) = 0
    rw [← map_mul, hprod, map_zero]
  · intro H
    apply hbad
    have ha : MatrixPencilRealizable (ampTrace r.trace) a b c := by
      obtain ⟨d, hd, U, hU, X, Y, Z, hX, hY, hZ, laws⟩ := H
      refine ⟨d, hd, U, hU, X, Y, Z, hX, hY, hZ, fun u v s k => ?_⟩
      rw [← hφ]
      change realPartTrace M.trace.toLinearMap (φ ((u • a + v • b + s • c)^k)) = _
      rw [map_pow, map_add, map_add, ← Complex.coe_smul, ← Complex.coe_smul v,
        ← Complex.coe_smul s, map_smul, map_smul, map_smul]
      exact laws u v s k
    have hm := column_pencil_forces_approximation r.trace r.normalized r.cyclic S hp hsum ha
    have hP := binaryProjectionEffects_approximable_implies r.trace r.normalized r.projections r.isProjection hm
    simpa only [← r.moments] using hP

end SynchronousBinary.Six
