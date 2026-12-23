import SynchronousBinary.Four.Exact.Blocks
import SynchronousBinary.Four.Approximation.FourObjectiveVariation
import SynchronousBinary.Four.Approximation.FourGenericMaximum
import SynchronousBinary.Matrix.Spectral.MatrixMomentTopology
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Maximizing over matrices in the smallest available dimension

The finite-dimensional instances of the trace and exponential-variation
lemmas use the project's ten-coordinate objective and moment convention.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module LinearMap FourGraded
open scoped Matrix.Norms.L2Operator ComplexOrder

def projectionTuples (d : ℕ) : Set (Fin 4 → Mat d) := {P | ∀ i, IsStarProjection (P i)}

lemma projections_compact (d : ℕ) : IsCompact (projectionTuples d) := by
  have h : IsClosed {A : Mat d | IsStarProjection A} := by
    have hm : Continuous (fun A : Mat d => A * A) := continuous_id.mul continuous_id
    simpa only [isStarProjection_iff', Set.ofPred_and, id_eq] using
      (isClosed_eq hm continuous_id).inter (isClosed_eq continuous_star continuous_id)
  have hc : IsClosed (projectionTuples d) := by
    simp only [projectionTuples, Set.ofPred_forall]
    exact isClosed_iInter fun i => h.preimage (continuous_apply i)
  apply (isCompact_pi_infinite (fun _ : Fin 4 => isCompact_closedBall (0 : Mat d) 1)).of_isClosed_subset hc
  intro P hP i
  simpa only [Metric.mem_closedBall, dist_zero_right] using IsStarProjection.norm_le _ (hP i)

lemma matrixMoments_continuous (d : ℕ) :
    Continuous (matrixMoments : (Fin 4 → Mat d) → Moment) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hm : Continuous (fun P : Fin 4 → Mat d => P i * P j) :=
    (continuous_apply i).mul (continuous_apply j)
  exact (Complex.continuous_re.comp hm.matrix_trace).div_const _

theorem realizedAt_compact (d : ℕ) : IsCompact {m | RealizedAt d m} := by
  have he : {m | RealizedAt d m} = matrixMoments '' projectionTuples d := by
    ext m
    exact ⟨fun ⟨P,hp,hm⟩ => ⟨P,hp,hm.symm⟩, fun ⟨P,hp,hm⟩ => ⟨P,hp,hm.symm⟩⟩
  rw [he]
  exact (projections_compact d).image (matrixMoments_continuous d)

def normalizedRealTrace (d : ℕ) : Mat d →L[ℝ] ℝ where
  toFun A := A.trace.re / d
  map_add' A B := by simp [Matrix.trace_add, add_div]
  map_smul' c A := by simp [Complex.real_smul, mul_div_assoc]
  cont := (Complex.continuous_re.comp (continuous_id (X := Mat d)).matrix_trace).div_const _

lemma normalizedRealTrace_apply {d : ℕ} (X : Mat d) :
    normalizedRealTrace d X = X.trace.re / d := rfl

private lemma trace_cyclic {d : ℕ} (A B : Mat d) :
    normalizedRealTrace d (A * B) = normalizedRealTrace d (B * A) := by
  change (A * B).trace.re / d = (B * A).trace.re / d
  rw [Matrix.trace_mul_comm]

private lemma trace_faithful {d : ℕ} (hd : 0 < d) (A : Mat d)
    (h : normalizedRealTrace d (star A * A) = 0) : A = 0 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  change (A.conjTranspose * A).trace.re / d = 0 at h
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  refine Complex.ext ((div_eq_zero_iff.mp h).resolve_right hd') ?_
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).2.symm

lemma stationary_of_matrix_commute {d : ℕ} {P : Fin 4 → Mat d} {a : Fin 6 → ℝ}
    (h : ∀ i, Commute (P i) (∑ j, sixWeights a i j • P j)) :
    Stationary (matrixOperator ∘ P) a := by
  intro i
  have hc := h i
  have he : (∑ j, sixWeights a i j • P j) =
      ∑ j, sixWeights (complexWeights a) i j • P j :=
    Finset.sum_congr rfl fun j _ => (sixWeights_complex_smul a i j (P j)).symm
  rw [he] at hc
  simpa only [map_sum, map_smul, Function.comp_apply, weighted] using hc.map matrixOperator

theorem stationary_of_maximum {d : ℕ} (hd : 0 < d) {P : Fin 4 → Mat d}
    (hp : ∀ i, IsStarProjection (P i)) (b : Fin 4 → ℝ) (a : Fin 6 → ℝ)
    (hm : ∀ m, RealizedAt d m → score b a m ≤ score b a (matrixMoments P)) :
    Stationary (matrixOperator ∘ P) a := by
  have hl := objective_maximum_local (normalizedRealTrace d) trace_cyclic P hp b a
    (fun Q hQ => hm _ ⟨Q,hQ,rfl⟩)
  apply stationary_of_matrix_commute
  intro i
  exact FourStationarity.commute_of_unitary_maximum _ trace_cyclic (trace_faithful hd) _ _
    (hp i).isSelfAdjoint (isSelfAdjoint_sum _ fun j _ =>
      (IsSelfAdjoint.all _).smul (hp j).isSelfAdjoint) (hl i)

/-- Choose the least dimension reaching the benchmark, then maximize there.
An invariant proper summand would force a smaller dimension to reach it. -/
theorem exists_irreducible_maximizer (b : Fin 4 → ℝ) (a : Fin 6 → ℝ) {m₀ : Moment}
    (h₀ : MatrixRealizable m₀) :
    ∃ (d : ℕ) (P : Fin 4 → Mat d), 0 < d ∧ (∀ i, IsStarProjection (P i)) ∧
      score b a m₀ ≤ score b a (matrixMoments P) ∧
      Irreducible (matrixOperator ∘ P) ∧ Stationary (matrixOperator ∘ P) a ∧
      (∀ m, RealizedAt d m → score b a m ≤ score b a (matrixMoments P)) ∧
      (∀ D, 0 < D → RealizedAt D m₀ → d ≤ D) := by
  classical
  let f := score b a
  let p := fun n : ℕ => 0 < n ∧ ∃ m, RealizedAt n m ∧ f m₀ ≤ f m
  have hex : ∃ n, p n := by
    obtain ⟨n,hn,hr⟩ := (matrix_iff_realizedAt _).mp h₀
    exact ⟨n,hn,m₀,hr,le_rfl⟩
  let d := Nat.find hex
  obtain ⟨hd,m,hr,hle⟩ := (show p d from Nat.find_spec hex)
  obtain ⟨q,⟨P,hp,rfl⟩,hmax⟩ := (realizedAt_compact d).exists_isMaxOn
    ⟨m,hr⟩ (fourObjective_continuous b a).continuousOn
  have hle' : f m₀ ≤ f (matrixMoments P) := hle.trans (hmax hr)
  refine ⟨d,P,hd,hp,hle',?_,stationary_of_maximum hd hp b a (fun _ h => hmax h),
    fun _ h => hmax h, fun _ hD hM => Nat.find_min' hex ⟨hD,m₀,hM,le_rfl⟩⟩
  apply irreducible_of_minimal_dimension (P := matrixOperator ∘ P) (fun i => (hp i).map matrixOperator) f
  intro n hn hlt M hM
  rw [matrixOperator_moments]
  rw [finrank_euclideanSpace_fin] at hlt
  apply lt_of_not_ge
  intro h
  exact hlt.not_ge (Nat.find_min' hex ⟨hn,M,hM,hle'.trans h⟩)

end SynchronousBinary.FourExact
