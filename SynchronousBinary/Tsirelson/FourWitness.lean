import SynchronousBinary.Tsirelson.FiveObstruction
import SynchronousBinary.Tsirelson.SpatialIrrational
import SynchronousBinary.Tsirelson.TiltWitness
import SynchronousBinary.Tsirelson.BinarySynchronousGame
import SynchronousBinary.Tsirelson.Four

/-! Restrict the five-question violations to the two different lists of
four questions. The fourth disagreement is strictly positive in each case,
as a fully synchronous commuting table at four questions is finite. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct ComplexOrder InnerProductSpace
variable {ι : Type}

lemma four_sync_finite : Cqc 4 ⊆ Cq 4 := by
  obtain ⟨h₁,h₂⟩ := equality_le_four (n := 4) (by decide) le_rfl
  exact h₂.ge.trans h₁.ge

theorem closing_witness (phys : Threshold.Physical.PhysicalInputFive) :
    ∃ p ∈ Qc (Fin 4), p ∉ Qa (Fin 4) ∧ ThreeSynchronous p := by
  obtain ⟨m,r,w,σ,t,hw,ht,he,hn⟩ := Five.obstruction phys
  let c : Fin 5 → ℝ := Fin.snoc (fun j => 2*w j) (-t)
  have hu : c (u 3) ≠ 0 := by
    rw [show c (u 3) = 2*w (Fin.last 3) from Fin.snoc_castSucc _ _ _]
    exact (mul_pos (by norm_num) (hw _)).ne'
  have hv : c (v 3) ≠ 0 := by
    rw [show c (v 3) = -t from Fin.snoc_last _ _]
    exact neg_ne_zero.mpr ht.ne'
  have h := proposition_7_5 (k := 3) r (-σ - ∑ i, w i) c hu hv
    (Five.affine_relation r w σ t he)
  have hc := (normal_moments_commuting_table (m := m) ⟨r⟩).1
  have hf := split_qc (k := 3) hc
  have ha : splitTable (k := 3) (binaryTable m) ∉ Qa _ := fun hp =>
    hn (quantum_closure_matrixApproximable (h.2.2.1.mp hp) (binary_sync m))
  exact ⟨_,hf,ha,three_of_split four_sync_finite hf (fun hh => ha (subset_closure hh))⟩

theorem five_game_of_failure (h : ¬ E 5) :
    ∃ g : Rule (Fin 5), Valid g ∧ SynchronousRule g ∧ GameGap g := by
  unfold E at h
  push Not at h
  obtain ⟨m,hm,hn⟩ := h
  obtain ⟨hp,hs⟩ := normal_moments_commuting_table hm
  obtain ⟨g,hg,h₁,h₂,_⟩ := synchronous_game_of_separation (ι := Fin 5)
    hp hs (fun ha => hn (quantum_closure_matrixApproximable ha hs.synchronous))
  exact ⟨g,hg,h₁,h₂⟩

end SynchronousBinary.Tsirelson.Binary
