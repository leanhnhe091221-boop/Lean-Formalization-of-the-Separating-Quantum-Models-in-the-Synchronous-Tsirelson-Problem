import SynchronousBinary.Tsirelson.BinarySpatial
import SynchronousBinary.FiniteSpatialApproximation

/-! The three binary coordinates control the full table. Approximation of a completed
tensor vector uses finite local subspaces and keeps both marginals in the estimates. -/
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
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma spatial_alice (E : ι → H →L[ℂ] H) (F : ι → K →L[ℂ] K) (ξ : Joint H K) (i j : ι) :
    alice (spatialTable E F ξ) i j = (inner ℂ (completedSpatial (E i) 1 ξ) ξ).re := by
  rw [spatial_eq,alice_table]
  exact inner_re_symm (𝕜 := ℂ) _ _

lemma spatial_bob (E : ι → H →L[ℂ] H) (F : ι → K →L[ℂ] K) (ξ : Joint H K) (i j : ι) :
    bob (spatialTable E F ξ) i j = (inner ℂ (completedSpatial 1 (F j) ξ) ξ).re := by
  rw [spatial_eq,bob_table]
  exact inner_re_symm (𝕜 := ℂ) _ _

omit [CompleteSpace H] [CompleteSpace K] in
lemma spatial_joint (E : ι → H →L[ℂ] H) (F : ι → K →L[ℂ] K) (ξ : Joint H K) (i j : ι) :
    spatialTable E F ξ i j true true =
      (inner ℂ (completedSpatial (E i) (F j) ξ) ξ).re :=
  inner_re_symm (𝕜 := ℂ) _ _

lemma binary_alice (m : Moments ι) (i j : ι) : alice (binaryTable m) i j = m i i := by
  simp [alice,binaryTable]

lemma binary_bob (m : Moments ι) (i j : ι) : bob (binaryTable m) i j = m j j := by
  simp [bob,binaryTable]

lemma Close.all_entries {p q : Table ι} {ε : ℝ} (h : Close ε p q)
    (hp : p ∈ Qc ι) (hq : q ∈ Qc ι) (i j : ι) (a b : Bool) :
    |p i j a b - q i j a b| ≤ 3 * ε := by
  obtain ⟨ha,hb,ht⟩ := h i j
  have hx := qc_sum hp i j
  have hy := qc_sum hq i j
  simp only [alice,bob,abs_le] at ha hb ht ⊢
  simp only [Fintype.sum_bool] at hx hy
  cases a <;> cases b <;> constructor <;> linarith

lemma Close.eq_of_zero {p q : Table ι} (h : Close 0 p q)
    (hp : p ∈ Qc ι) (hq : q ∈ Qc ι) : p = q := by
  funext i j a b
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using h.all_entries hp hq i j a b))

variable [Fintype ι]

theorem qa_close {p : Table ι} (hp : p ∈ Qa ι) {ε : ℝ} (he : 0 < ε) :
    ∃ q ∈ Q ι, Close ε q p := by
  obtain ⟨q,hq,hd⟩ := Metric.mem_closure_iff.mp hp (ε/2) (half_pos he)
  rw [dist_comm] at hd
  simp only [dist_pi_lt_iff (half_pos he),Real.dist_eq,abs_lt] at hd
  refine ⟨q,hq,fun i j => ?_⟩
  simp only [alice,bob,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;>
    linarith [hd i j true false,hd i j false true,hd i j true true]

theorem qa_of_close {p : Table ι} (hp : p ∈ Qc ι)
    (h : ∀ ε : ℝ, 0 < ε → ∃ q ∈ Q ι, Close ε q p) : p ∈ Qa ι := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨q,hq,hc⟩ := h (ε/4) (by positivity)
  refine ⟨q,hq,?_⟩
  rw [dist_comm]
  simp only [dist_pi_lt_iff hε,Real.dist_eq]
  intro i j a b
  exact (hc.all_entries (qs_subset_qc (q_subset_qs hq)) hp i j a b).trans_lt (by linarith)

theorem qs_subset_qa : Qs ι ⊆ Qa ι := by
  intro p hp
  apply qa_of_close (qs_subset_qc hp)
  obtain ⟨H,K,_,_,_,_,_,_,E,F,ξ,hE,hF,hξ,rfl⟩ := hp
  intro ε hε
  obtain ⟨V,W,hV,hW,P,R,x,hP,hR,hx,h⟩ :=
    exists_finite_spatial_projection_approximation E hE F hF (fun _ : Unit => ξ)
      (fun _ => hξ) ε hε
  obtain ⟨d,e,hd,he,A,B,y,hA,hB,hy,heq⟩ :=
    exists_euclidean_tensor_projection_model P hP R hR x hx
  refine ⟨tensorTable A B (y ()),⟨d,e,hd,he,A,B,y (),hA,hB,hy (),rfl⟩,?_⟩
  have bound (i j : Option ι) :
      |(inner ℂ (TensorProduct.mapL (Option.elim' 1 A i) (Option.elim' 1 B j)
          (y ())) (y ())).re -
        (inner ℂ (completedSpatial (Option.elim' 1 E i) (Option.elim' 1 F j) ξ) ξ).re| ≤ ε := by
    rw [heq]
    exact (h i j ()).le
  rw [← spatial_coe]
  intro i j
  simp only [spatial_alice,spatial_bob,spatial_joint,completedSpatial_coe,
    UniformSpace.Completion.inner_coe]
  exact ⟨bound (some i) none,bound none (some j),bound (some i) (some j)⟩

end SynchronousBinary.Tsirelson.Binary
