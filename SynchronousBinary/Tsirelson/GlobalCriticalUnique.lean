import SynchronousBinary.Tsirelson.GlobalCriticalInstances
import Mathlib.Topology.Algebra.Star.Unitary

/-! Lemma 12.2. Local uniqueness modulo the physical unitary orbit.
Comparing against any second stationary point with small ambient
gradient shows that its orbit distance is zero. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower

open MatrixAnalysis
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {d : ℕ} [NeZero d]

theorem matrix_attainment (P R : Fin 4 → CMatrix d) :
    ∃ u : unitary (CMatrix d), orbitSq (matrixTrace d) P R =
      distSq (matrixTrace d) P (rotate u R) := by
  have hsub : (unitary (CMatrix d) : Set (CMatrix d)) ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (CStarRing.norm_coe_unitary (⟨x,hx⟩ : unitary (CMatrix d))).le
  have hk := (isCompact_closedBall _ _).of_isClosed_subset isClosed_unitary hsub
  let : CompactSpace (unitary (CMatrix d)) := isCompact_iff_compactSpace.mp hk
  have hc : Continuous (fun u : unitary (CMatrix d) => distSq (matrixTrace d) P (rotate u R)) := by
    have ht : Continuous ((matrixTrace d).toPreGNS) :=
      (matrixTrace d).toPreGNS.continuous_of_finiteDimensional
    unfold distSq two rotate act
    fun_prop
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  refine ⟨u,le_antisymm (orbit_le _ P R u) ?_⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨w,rfl⟩
  exact hu (Set.mem_univ w)

theorem matrix_unique {D : Data} {P R : Fin 4 → CMatrix d} {c ε : ℝ}
    (hco : Coercive (matrixTrace d) (D.energy (matrixTrace d)) R c)
    (hε : 0 ≤ ε) (hsmall : 84*ε < c)
    (hD : D.Regular ε) (hb : ∀ i, |D.b i| ≤ ε) (hg : ∀ t ∈ SmoothTrace.Interval, |D.g t| ≤ ε)
    (hr : Projections R) (hp : Projections P)
    (hs : ‖D.residual P‖ ≤ ε) (hc : ∀ i, Commute (D.grad P i) (P i)) :
    ∃ u : unitary (CMatrix d), P = rotate u R := by
  let τ := matrixTrace d
  have cyc := (repairable_matrix d).cyclic
  have hgrad := D.grad_norm_of_residual hD hb hg hs hp
  have hdom := D.dominates τ cyc (by positivity : 0 ≤ 7*ε)
    (hD.mono (by linarith)) hp hc hgrad
  obtain ⟨u,hu⟩ := matrix_attainment P R
  have h₁ := hco P hp
  rw [hu] at h₁
  have h₂ := hdom (rotate u R) (rotate_proj u hr)
  rw [D.invariant τ cyc hD.cf R hr u] at h₂
  have hd : dist₁ τ (rotate u R) P = dist₁ τ P (rotate u R) :=
    Finset.sum_congr rfl fun i _ => two_symm τ _ _
  rw [hd] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (dist₁_bounds τ P (rotate u R)).2 hε
  have h₄ := sq_nonneg (two τ ((∑ i, rotate u R i) - ∑ i, P i))
  have h₀ : distSq τ P (rotate u R) ≤ 0 := by
    by_contra! hpos
    have hlt := mul_lt_mul_of_pos_right hsmall hpos
    unfold τ at *
    linarith only [h₁,h₂,h₃,h₄,hlt]
  refine ⟨u,?_⟩
  funext i
  have hi : two τ (P i - rotate u R i)^2 ≤ 0 :=
    (Finset.single_le_sum (f := fun j => two τ (P j - rotate u R j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h₀
  unfold τ at hi
  rw [two,matrixTrace_norm] at hi
  exact sub_eq_zero.mp ((hsNorm_eq_zero_iff _).mp
    (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))))

/-- No rank restrictions are required for a second nearby stationary
tuple. The size of the neighborhood is uniform over the multiplicity. -/
theorem local_unique (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ D : Data, D.z = 2+2/size n → D.Regular ε → (∀ i, |D.b i| ≤ ε) →
      (∀ t ∈ SmoothTrace.Interval, |D.g t| ≤ ε) →
      ∀ R : Fin 4 → Mat n, shiftSize (displacement R) ≤ ε →
      (∀ i, IsStarProjection (R i)) → (∀ i, Commute (D.physicalGrad R i) (R i)) →
      ∀ (d : ℕ) [NeZero d] (F : Site n → Site n → CMatrix d) (hF : Rigid.MatrixUnits F)
        (P : Fin 4 → CMatrix d), Projections P → (∀ i, ‖P i - anchor F i‖ ≤ ε/4) →
        (∀ i, Commute (D.grad P i) (P i)) →
        ∃ u : unitary (CMatrix d), P = rotate u (fun i => ampHom hF (R i)) := by
  obtain ⟨t,c,ht,hc,H⟩ := physical_stability n
  let ε := min t (c/100)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε ≤ t := min_le_left _ _
  refine ⟨ε,hε,?_⟩
  intro D hz hD hb hg R hR hr hcomm d _ F hF P hp hδ hstat
  have h := H D hz (hD.mono he) (fun i => (hb i).trans he)
    (fun i hi => (hg i hi).trans he) R (hR.trans he) hr hcomm
  have ht' : 84*ε < c := by linarith [show ε ≤ c/100 from min_le_right _ _]
  refine matrix_unique (h _ _ (repairable_matrix d) F hF) hε.le ht' hD hb hg
    (fun i => (hr i).map _) hp ?_ hstat
  have hae : ∑ i, anchor F i = D.z • (1:CMatrix d) := by rw [hz]; exact base_sum hF
  rw [Data.residual,←hae,←Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hδ i)).trans
    (by simp; linarith))

end SynchronousBinary.Tsirelson.GlobalCritical
