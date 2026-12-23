import SynchronousBinary.Shared.Hyperfinite.HyperfiniteProjectionRepresentatives
import SynchronousBinary.Shared.Traces.FiniteTracialMomentCorrespondence
import SynchronousBinary.Shared.Analysis.GrowingMatrixApproximation

/-! Matrix-approximable moments have exact projection realizations in the
actual bounded-R-sequence tracial ultrapower of the fixed hyperfinite model. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Hyperfinite
open MatrixAnalysis Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator

theorem matrixApproximable_ultrapower_realization {ι : Type*} [Fintype ι]
    (m : Moments ι) (hm : MatrixApproximable m) :
    ∃ Q : ι → Ultrapower, (∀ i, IsStarProjection (Q i)) ∧
      ∀ i j, (ultrapowerTrace (Q i*Q j)).re=m i j := by
  classical
  obtain ⟨dims,hd,_,P,hP,hconv⟩ := matrixApproximable_growing_sequence m hm
  choose π hπ htrace using fun n => every_matrix_dimension (dims n) (hd n)
  let B (i : ι) : TracialUltrapower.BoundedSequence ℕ R.toStarSubalgebra :=
    ⟨fun n => π n (P n i),⟨1,zero_le_one,fun n =>
      IsStarProjection.norm_le _ ((hP n i).map (π n))⟩⟩
  have hB (i : ι) : IsStarProjection (B i) := by
    constructor
    · apply Subtype.ext; funext n
      exact ((hP n i).map (π n)).isIdempotentElem.eq
    · apply Subtype.ext; funext n
      exact ((hP n i).map (π n)).isSelfAdjoint.star_eq
  let F := TracialUltrapower.quotientStarAlgHom trace trace_cyclic (hyperfilter ℕ : Filter ℕ)
  refine ⟨fun i => F (B i),fun i => (hB i).map F,?_⟩
  intro i j
  rw [← map_mul F]
  change (TracialUltrapower.sequenceUltratrace trace (hyperfilter ℕ) (B i*B j)).re=m i j
  apply tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp
    (TracialUltrapower.sequenceUltratrace_tendsto trace trace_one (hyperfilter ℕ) (B i*B j)))
  have ht := (hconv i j).mono_left Nat.hyperfilter_le_atTop
  change Tendsto (fun n => (trace (π n (P n i)*π n (P n j))).re)
    (hyperfilter ℕ : Filter ℕ) (nhds (m i j))
  simpa only [← map_mul,htrace] using ht



theorem ultrapowerTrace_projection_product_real (p q : Ultrapower)
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    ((ultrapowerTrace (p*q)).re : ℂ)=ultrapowerTrace (p*q) := by
  apply Complex.conj_eq_iff_re.mp
  change star (ultrapowerTrace (p*q))=ultrapowerTrace (p*q)
  unfold ultrapowerTrace
  rw [← TracialUltrapower.ultratrace_star trace trace_cyclic trace_one (hyperfilter ℕ),
    star_mul,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq]
  exact TracialUltrapower.ultratrace_mul_comm trace trace_cyclic trace_one (hyperfilter ℕ) q p

theorem matrixApproximable_iff_ultrapower_realization {ι : Type*} [Fintype ι] (m : Moments ι) :
    MatrixApproximable m ↔ ∃ Q : ι → Ultrapower, (∀ i, IsStarProjection (Q i)) ∧
      ∀ i j, ultrapowerTrace (Q i*Q j)=(m i j : ℂ) := by
  constructor
  · intro hm
    obtain ⟨Q,hQ,hm⟩ := matrixApproximable_ultrapower_realization m hm
    refine ⟨Q,hQ,fun i j => ?_⟩
    rw [← ultrapowerTrace_projection_product_real _ _ (hQ i) (hQ j),hm]
  · rintro ⟨Q,hQ,hm⟩
    have ha := ultrapower_projection_moments_approximable Q hQ
    simpa only [hm,Complex.ofReal_re] using ha

/-- The paper's finite tracial moment closure, in the actual R-sequence quotient. -/
theorem finite_tracial_closure_iff_ultrapower_realization {ι : Type*} [Fintype ι] (m : Moments ι) :
    m ∈ closure {m : Moments ι | FiniteTracialRealizable m} ↔
      ∃ Q : ι → Ultrapower, (∀ i, IsStarProjection (Q i)) ∧
        ∀ i j, ultrapowerTrace (Q i*Q j)=(m i j : ℂ) := by
  rw [QuantumCorrelations.finite_tracial_closure_eq_matrix_closure,
    ← matrixApproximable_iff_mem_closure,matrixApproximable_iff_ultrapower_realization]



end SynchronousBinary.Hyperfinite
