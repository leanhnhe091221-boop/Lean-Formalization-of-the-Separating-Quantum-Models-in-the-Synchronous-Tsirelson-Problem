import SynchronousBinary.Shared.Correlations.Approximation
import SynchronousBinary.Matrix.Projections.MatrixProjectionUltralimit
import SynchronousBinary.Matrix.Spectral.MatrixMomentTopology
import SynchronousBinary.Six.Pencils.SixSupportSeparation
import Mathlib.Topology.Sequences

/-! Countably many projection rows in *one* matrix tracial ultraproduct. The
closure below is pointwise even on infinite index sets; it is not the uniform
`MatrixApproximable` predicate. Finite satisfiability is used before taking any
ultraproduct, and a countable product permits sequential approximation. -/
noncomputable section
namespace SynchronousBinary.Six
open Set Filter MatrixAnalysis
open scoped Topology ComplexOrder

def matrixHull (I : Type*) : Set (Moments I) := closure {m | MatrixRealizable m}

lemma matrixHull_compact (I : Type*) : IsCompact (matrixHull I) := by
  apply (isCompact_Icc : IsCompact (Set.Icc (0 : Moments I) 1)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro m hm
  have ha := matrixRealizable_admissible m hm
  refine ⟨ha.2.1, ?_⟩
  intro i j
  have h1 := ha.2.2.1 i j
  have h2 := ha.2.2.2 i i
  change m i j ≤ 1
  linarith

lemma matrixHull_reindex {I J : Type*} {m : Moments I} (h : m ∈ matrixHull I) (f : J → I) :
    (fun i j => m (f i) (f j)) ∈ matrixHull J := by
  let R (m : Moments I) : Moments J := fun i j => m (f i) (f j)
  have hR : Continuous R := by unfold R; fun_prop
  apply (closure_minimal (t := R ⁻¹' matrixHull J) _ (isClosed_closure.preimage hR)) h
  exact fun n hn => subset_closure (matrixRealizable_reindex n hn f)

lemma matrixHull_nonempty (I : Type*) : (matrixHull I).Nonempty := by
  refine ⟨_, subset_closure ⟨1, by decide, fun _ => 0, fun _ => ?_, rfl⟩⟩
  exact ⟨zero_mul _, Matrix.conjTranspose_zero⟩

/-- Exact, countable, entrywise moment realization in the canonical concrete
quotient. Only one dimension sequence and one free ultrafilter occur. -/
theorem matrixHull_countable_realization {I : Type*} [Countable I] {m : Moments I} (hm : m ∈ matrixHull I) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Q : I → MatrixFiniteOperatorAlgebra d hd (hyperfilter ℕ)),
      (∀ i, IsStarProjection (Q i)) ∧ ∀ i j, (matrixFiniteTrace d hd (hyperfilter ℕ) (Q i*Q j)).re = m i j := by
  obtain ⟨v, hv, lim⟩ := mem_closure_iff_seq_limit.mp hm
  choose d hd P hP he using (fun n => (hv n : MatrixRealizable (v n)))
  let U := hyperfilter ℕ
  let F := (matrixFiniteEmbedding d hd U).comp (matrixQuotientStarAlgHom d (U : Filter ℕ))
  have hproj (n i) : IsStarProjection (P n i) := ⟨(hP n i).1, (hP n i).2⟩
  let X (i : I) := boundedProjectionSequence d (fun n => P n i) (fun n => hproj n i)
  refine ⟨d, hd, fun i => F (X i), fun i => (boundedProjectionSequence_isProjection d _ _).map F, ?_⟩
  intro i j
  have row := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim i) j
  have lim' : Tendsto (fun n => (normalizedTrace ((X i * X j).val n)).re) atTop (𝓝 (m i j)) := by
    convert row using 1
    funext n
    rw [he n]
    change ((Matrix.trace (P n i * P n j))/(d n : ℂ)).re = _
    exact Complex.div_natCast_re ..
  have hom := Complex.continuous_re.continuousAt.tendsto.comp
    (matrixSequenceUltratrace_tendsto d hd U (X i*X j))
  rw [← map_mul]
  change (matrixFiniteTrace d hd U (matrixFiniteEmbedding d hd U (matrixQuotientMk d (U:Filter ℕ) (X i*X j)))).re = _
  rw [matrixFiniteTrace_embedding, matrixUltratrace_mk]
  exact tendsto_nhds_unique hom (lim'.mono_left Nat.hyperfilter_le_atTop)

/-- Pass from separately fitted finite lists of closed scalar constraints to one
model. This includes mixtures of exact equalities and one-sided inequalities. -/
theorem matrixHull_simultaneous {I J : Type*} [Countable I] (C : J → Set (Moments I)) (hc : ∀ j, IsClosed (C j))
    (finite : ∀ s : Finset J, ∃ m ∈ matrixHull I, ∀ j ∈ s, m ∈ C j) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Q : I → MatrixFiniteOperatorAlgebra d hd (hyperfilter ℕ)),
      (∀ i, IsStarProjection (Q i)) ∧ ∀ j, (fun k l => (matrixFiniteTrace d hd (hyperfilter ℕ) (Q k*Q l)).re) ∈ C j := by
  obtain ⟨m, hm, hall⟩ := (matrixHull_compact I).inter_iInter_nonempty C hc (fun s => by
    obtain ⟨m, hm, H⟩ := finite s
    exact ⟨m, hm, mem_iInter₂.mpr H⟩)
  obtain ⟨d, hd, Q, hp, hQ⟩ := matrixHull_countable_realization hm
  refine ⟨d, hd, Q, hp, fun j => ?_⟩
  simpa only [hQ] using mem_iInter.mp hall j

end SynchronousBinary.Six
