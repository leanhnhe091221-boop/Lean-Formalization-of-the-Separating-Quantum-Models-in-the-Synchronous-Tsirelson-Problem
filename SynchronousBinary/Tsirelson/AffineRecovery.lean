import SynchronousBinary.Tsirelson.AffineExtension
import SynchronousBinary.NormalCommutingMomentCorrespondence

/-! The exact, spatial and closure implications of Proposition 7.5.
The quantitative estimate is also part of the public statement. -/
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
variable {k : ℕ} {q : Table (Fin (k+2))} {c₀ : ℝ} {c : Fin (k+2) → ℝ}

theorem split_q (h : q ∈ Q _) : splitTable q ∈ Q _ := by
  obtain ⟨d,e,hd,he,A,B,x,hA,hB,hx,rfl⟩ := h
  exact ⟨d,e,hd,he,A ∘ aList,B ∘ bList,x,fun i => hA _,fun j => hB _,hx,rfl⟩

theorem split_qs (h : q ∈ Qs _) : splitTable q ∈ Qs _ := by
  obtain ⟨H,K,_,_,_,_,_,_,A,B,x,hA,hB,hx,rfl⟩ := h
  exact ⟨H,K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    A ∘ aList,B ∘ bList,x,fun i => hA _,fun j => hB _,hx,rfl⟩

theorem split_qa (h : q ∈ Qa _) : splitTable q ∈ Qa _ := by
  have ht : Set.MapsTo (@splitTable k) (Q _) (Q _) := fun _ h => split_q h
  exact ht.closure (by unfold splitTable; fun_prop) h

theorem split_qc (h : q ∈ Qc _) : splitTable q ∈ Qc _ := by
  obtain ⟨H,_,_,_,A,B,x,hx,hA,hB,hc,rfl⟩ := h
  exact ⟨H,inferInstance,inferInstance,inferInstance,A ∘ aList,B ∘ bList,x,hx,
    fun i => hA _,fun j => hB _,fun i j => hc _ _,rfl⟩

lemma close_self {p : Table ι} : Close 0 p p := by
  intro i j
  simp

lemma recovery_zero : recoveryError c₀ c 0 = 0 := by
  simp [recoveryError,gramError]

lemma recovery_small {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ recoveryError c₀ c ε < η := by
  have hc : Continuous (recoveryError c₀ c) := by unfold recoveryError gramError; fun_prop
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) η hη
  refine ⟨δ/2,half_pos hd,?_⟩
  have he := h (x := δ/2) (by rw [Real.dist_eq,sub_zero,abs_of_pos (half_pos hd)]; linarith)
  rw [recovery_zero,Real.dist_eq,sub_zero] at he
  exact (le_abs_self _).trans_lt he

lemma extend_q (h : ExtensionBound q c₀ c) {p : Table (Fin (k+1))} (hp : p ∈ Q _)
    {ε : ℝ} (he : 0 ≤ ε) (hc : Close ε p (splitTable q)) :
    ∃ t ∈ Q (Fin (k+2)), Close (recoveryError c₀ c ε) t q := by
  obtain ⟨d,e,hd,he',E,F,x,hE,hF,hx,rfl⟩ := hp
  rw [← spatial_coe] at hc
  obtain ⟨A,B,hA,hB,_,_,ht⟩ := h E F x hE hF ((UniformSpace.Completion.norm_coe _).trans hx)
    ε he hc
  rw [spatial_coe] at ht
  exact ⟨_,⟨d,e,hd,he',A,B,x,hA,hB,hx,rfl⟩,ht⟩

theorem recover_q (h : ExtensionBound q c₀ c) (hq : q ∈ Qc _) :
    splitTable q ∈ Q _ ↔ q ∈ Q _ := by
  refine ⟨fun hp => ?_,split_q⟩
  obtain ⟨t,ht,hc⟩ := extend_q h hp le_rfl close_self
  rw [recovery_zero] at hc
  exact hc.eq_of_zero (qs_subset_qc (q_subset_qs ht)) hq ▸ ht

theorem recover_qs (h : ExtensionBound q c₀ c) (hq : q ∈ Qc _) :
    splitTable q ∈ Qs _ ↔ q ∈ Qs _ := by
  refine ⟨fun hp => ?_,split_qs⟩
  obtain ⟨H,K,_,_,_,_,_,_,E,F,x,hE,hF,hx,he⟩ := hp
  obtain ⟨A,B,hA,hB,_,_,ht⟩ := h E F x hE hF hx 0 le_rfl (by rw [he]; exact close_self)
  have hs : spatialTable A B x ∈ Qs _ :=
    ⟨H,K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
     A,B,x,hA,hB,hx,rfl⟩
  rw [recovery_zero] at ht
  exact ht.eq_of_zero (qs_subset_qc hs) hq ▸ hs

theorem recover_qa (h : ExtensionBound q c₀ c) (hq : q ∈ Qc _) :
    splitTable q ∈ Qa _ ↔ q ∈ Qa _ := by
  refine ⟨fun hp => qa_of_close hq ?_,split_qa⟩
  intro η hη
  obtain ⟨ε,hε,hδ⟩ := recovery_small (c₀ := c₀) (c := c) hη
  obtain ⟨p,hp',hc⟩ := qa_close hp hε
  obtain ⟨t,ht,hd⟩ := extend_q h hp' hε.le hc
  exact ⟨t,ht,fun i j => ⟨(hd i j).1.trans hδ.le,(hd i j).2.1.trans hδ.le,
    (hd i j).2.2.trans hδ.le⟩⟩

end SynchronousBinary.Tsirelson.Binary

namespace SynchronousBinary.Tsirelson
open Binary QuantumCorrelations

/-- Proposition 7.5. Labels are zero-based, so the last two are k and k+1.
The result also holds without common questions (k = 0). -/
theorem proposition_7_5 {k : ℕ} {m : Moments (Fin (k+2))} (r : NormalTracialRealization m)
    (c₀ : ℝ) (c : Fin (k+2) → ℝ) (hu : c (u k) ≠ 0) (hv : c (v k) ≠ 0)
    (hrel : c₀ • (1 : r.algebra.toStarSubalgebra) + ∑ i, c i • r.projections i = 0) :
    (splitTable (binaryTable m) ∈ Q _ ↔ binaryTable m ∈ Q _) ∧
    (splitTable (binaryTable m) ∈ Qs _ ↔ binaryTable m ∈ Qs _) ∧
    (splitTable (binaryTable m) ∈ Qa _ ↔ binaryTable m ∈ Qa _) ∧
    ExtensionBound (binaryTable m) c₀ c := by
  have h : ExtensionBound (binaryTable m) c₀ c := extend_strategy r c₀ c hu hv hrel
  have hq : binaryTable m ∈ Qc _ :=
    (normal_moments_commuting_table (m := m) ⟨r⟩).1
  exact ⟨recover_q h hq,recover_qs h hq,recover_qa h hq,h⟩

end SynchronousBinary.Tsirelson
