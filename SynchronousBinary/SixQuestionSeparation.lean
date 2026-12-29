import SynchronousBinary.SixClockContinuity

/-! The revised manuscript's unconditional separation for six binary
measurements. Synchrony is imposed after taking the finite-tensor closure,
with exactly the physical definitions used for the eight-question result. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Six
open Real Filter Finset Front MatrixAnalysis Path.BlockTrace ClockIntegral Word
open scoped Real Topology CStarAlgebra ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical

/-- The six-row hypothesis transfers *all* clock scores, including data with
coincident limiting lengths. The perturbations are uniform in the competitor. -/
theorem structured_clock_transfer (eq : StructuredApproximation) : ClockComparison := by
  intro I J _ _ _ _ a α u b β v ap bp B F E k win
  obtain ⟨f,fi,fa,fl⟩ := distinct_approximants a
  obtain ⟨g,gi,gb,gl⟩ := distinct_approximants b
  let τ := realPartTrace B.trace.toLinearMap; let s := clockScore τ F E a α u b β v; let t := (k+s)/2
  have ks : k<s := win; have ts : t<s := by dsimp [t]; linarith only [ks]
  have h := uniform_length_limit a α u b β v ap bp f g fa gb fl gl (fun _=>sourceLaw B F E)
  change Tendsto (fun n=>clockScore τ F E (f n) α u (g n) β v-s) atTop (𝓝 0) at h
  have src : Tendsto (fun n=>clockScore τ F E (f n) α u (g n) β v) atTop (𝓝 s) := by simpa only [sub_add_cancel,zero_add] using h.add_const s
  obtain ⟨N,high⟩ := eventually_atTop.mp (src.eventually (lt_mem_nhds ts))
  let z := fun n : ℕ=>n+N; have zt : Tendsto z atTop atTop := tendsto_add_atTop_nat N
  have pick (n) : ∃ d : ℕ,0<d ∧ ∃ (L : Resolution I (CMatrix d)) (R : Resolution J (CMatrix d)),t<clockScore (mTrace d) L R (f (z n)) α u (g (z n)) β v :=
    separated_clock eq _ _ _ _ _ _ (fun i=>(ap i).trans_le (fa _ i)) (fun j=>(bp j).trans_le (gb _ j)) (fi _) (gi _) B F E (high _ (by dsimp [z]; omega))
  choose d pos L R gt using pick
  have err := uniform_length_limit a α u b β v ap bp (fun n=>f (z n)) (fun n=>g (z n)) (fun n=>fa _) (fun n=>gb _) (fun i=>(fl i).comp zt) (fun j=>(gl j).comp zt) (fun n=>finiteLaw (d n) (pos n) (L n) (R n))
  have gap : 0<t-k := by dsimp [t]; linarith only [ks]
  obtain ⟨n,hn⟩ := (err.eventually_lt_const gap).exists
  change clockScore (realPartTrace (matrixState (d n)).toLinearMap) (L n) (R n) (f (z n)) α u (g (z n)) β v-clockScore (realPartTrace (matrixState (d n)).toLinearMap) (L n) (R n) a α u b β v<t-k at hn
  rw [matrixState_real] at hn
  exact ⟨d n,pos n,L n,R n,by linarith only [hn,gt n]⟩

theorem no_structured_approximation : ¬ StructuredApproximation :=
  fun h => not_clockComparison (structured_clock_transfer h)

theorem clock_transfer (eq : qa (Fin 6) = qc (Fin 6)) : ClockComparison := by
  apply structured_clock_transfer
  intro N P hp γ r d t _ _ _ _ _ _ _ _ R hR
  apply (equality_iff_all_moments _).mp eq
  have hX (i : Fin 6) : IsStarProjection (Fin.snoc (α:=fun _ => Coeff N) P R i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hR
    · simpa only [Fin.snoc_castSucc] using hp j
  exact ⟨(cstar_normal_tracial_realization N.trace N.normalized N.cyclic _ hX).choose⟩

/-- Strict containment with no transfer premise. -/
theorem six_strict : qa (Fin 6) ⊂ qc (Fin 6) := six_strict_of_clock_transfer clock_transfer

theorem exists_six_nonapproximable_normal_moments :
    ∃ m : Moments (Fin 6), Nonempty (NormalTracialRealization m) ∧ ¬MatrixApproximable m :=
  six_strict_iff_exists_nonapproximable.mp six_strict
end SynchronousBinary.Six

namespace SynchronousBinary.QuantumCorrelations

/-- A synchronous six-input, binary-output commuting correlation outside
the closure of all finite tensor-product correlations. -/
theorem exists_six_synchronous_separation :
    ∃ p : Table (Fin 6), CommutingRealizable p ∧ SynchronousTable p ∧
      p ∉ closure {q : Table (Fin 6) | FiniteTensorRealizable q} := by
  obtain ⟨m,hm,hn⟩ := Six.exists_six_nonapproximable_normal_moments
  have hp := normal_moments_commuting_table hm
  exact ⟨binaryTable m,hp.1,hp.2,fun h=>hn (quantum_closure_matrixApproximable h hp.2.synchronous)⟩

/-- `C^s_qa(6,2) ⊊ C^s_qc(6,2)` in the same set-theoretic form as the original
`eight_question_synchronous_quantum_strict_subset`. -/
theorem six_question_synchronous_quantum_strict_subset :
    {p : Table (Fin 6) | p ∈ closure {q : Table (Fin 6) | FiniteTensorRealizable q} ∧ SynchronousTable p} ⊂
      {p : Table (Fin 6) | CommutingRealizable p ∧ SynchronousTable p} := Six.six_strict

/-- The non-equality requested in the statement of the manuscript. -/
theorem six_question_synchronous_quantum_ne :
    {p : Table (Fin 6) | p ∈ closure {q : Table (Fin 6) | FiniteTensorRealizable q} ∧ SynchronousTable p} ≠
      {p : Table (Fin 6) | CommutingRealizable p ∧ SynchronousTable p} :=
  (Set.ssubset_iff_subset_ne.mp six_question_synchronous_quantum_strict_subset).2

end SynchronousBinary.QuantumCorrelations
