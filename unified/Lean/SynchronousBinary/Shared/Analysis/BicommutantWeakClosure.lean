import SynchronousBinary.Shared.Analysis.BicommutantFiniteApproximation
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Analysis.SpecificLimits.Basic

/-! The finite-vector approximation proves the double-commutant theorem
needed to turn an actual weakly closed operator algebra into a von Neumann algebra. -/
noncomputable section
namespace SynchronousBinary.Bicommutant
open Filter HilbertMatrix
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem mem_weakClosure_of_bicommutant (A : StarSubalgebra ℂ (H →L[ℂ] H)) (T : H →L[ℂ] H)
    (hT : T∈Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H)))) :
    ContinuousLinearMapWOT.ofCLM T∈closure
      (ContinuousLinearMapWOT.ofCLM '' (A : Set (H →L[ℂ] H))) := by
  classical
  have hex (j : Finset H × ℕ) : ∃ a : A, ∀ x∈j.1,
      ‖a.val x-T x‖<1/((j.2:ℝ)+1) := by
    let v : Space j.1 H := WithLp.toLp 2 (fun x => x.val)
    obtain ⟨a,ha⟩ := finite_vector_approximation A T hT v (1/((j.2:ℝ)+1)) (by positivity)
    exact ⟨a,fun x hx => ha ⟨x,hx⟩⟩
  choose f hf using hex
  have hpoint (x : H) : Tendsto (fun j : Finset H × ℕ => (f j).val x) atTop (𝓝 (T x)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
    refine ⟨({x},n),?_⟩
    intro j hj
    rw [dist_eq_norm]
    exact (hf j x (hj.1 (Finset.mem_singleton_self x))).trans (hn j.2 hj.2)
  have hweak : Tendsto (fun j : Finset H × ℕ => ContinuousLinearMapWOT.ofCLM (f j).val)
      atTop (𝓝 (ContinuousLinearMapWOT.ofCLM T)) := by
    apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
    intro x y
    exact (show Continuous (fun z : H => inner ℂ y z) from continuous_const.inner continuous_id).continuousAt.tendsto.comp
      (hpoint x)
  exact isClosed_closure.mem_of_tendsto hweak (Eventually.of_forall (fun j =>
    subset_closure ⟨(f j).val,(f j).property,rfl⟩))

theorem wotClosed_bicommutant (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (hclosed : IsClosed (ContinuousLinearMapWOT.ofCLM '' (A : Set (H →L[ℂ] H)))) :
    Set.centralizer (Set.centralizer (A : Set (H →L[ℂ] H)))=(A : Set (H →L[ℂ] H)) := by
  ext T
  constructor
  · intro hT
    have h := mem_weakClosure_of_bicommutant A T hT
    rw [hclosed.closure_eq] at h
    obtain ⟨a,ha,he⟩ := h
    have he' : a=T := congrArg ContinuousLinearMapWOT.toCLM he
    exact he' ▸ ha
  · intro hT a ha
    exact (ha T hT).symm

def ofWOTClosed (A : StarSubalgebra ℂ (H →L[ℂ] H))
    (hclosed : IsClosed (ContinuousLinearMapWOT.ofCLM '' (A : Set (H →L[ℂ] H)))) :
    VonNeumannAlgebra H where
  toStarSubalgebra := A
  centralizer_centralizer' := wotClosed_bicommutant A hclosed

end SynchronousBinary.Bicommutant
