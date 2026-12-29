import SynchronousBinary.Tsirelson.AffineRecovery
import SynchronousBinary.Tsirelson.BinaryClosure
import SynchronousBinary.Tsirelson.SpatialEigen
import SynchronousBinary.Tsirelson.FiveFixedPoint
import SynchronousBinary.QuantumClosureSynchronousApproximation

/-! The middle separation in Corollary 7.6. Only the scalar-sum obstruction
is needed. We prove it for spatial strategies directly, without assuming a
finite-dimensional realization theorem for synchronous spatial tables. -/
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

lemma binary_sync (m : Moments ι) (i : ι) (a b : Bool) (h : a ≠ b) :
    binaryTable m i i a b = 0 := by
  cases a <;> cases b <;> simp_all [binaryTable]

lemma spatial_scalar_sum [Fintype ι] {m : Moments ι}
    (r : NormalTracialRealization m) {a : ℝ}
    (hsum : (-a) • (1 : r.algebra.toStarSubalgebra) + ∑ i, r.projections i = 0)
    (hi : Irrational a) : binaryTable m ∉ Qs ι := by
  rintro ⟨H,K,_,_,_,_,_,_,P,R,ξ,hp,hr,hx,he⟩
  let A i := onA K (P i)
  let B i := onB H (R i)
  have hA (i) : IsStarProjection (A i) := (hp i).map _
  have hB (i) : IsStarProjection (B i) := (hr i).map _
  rw [spatial_eq] at he
  have ht : table A B ξ = binaryTable m := he
  have hs := synchronous_vectors A B ξ hA hB (by rw [ht]; exact binary_sync m)
  apply Slices.no_irrational P R hp hr hx hs hi
  have e (i j) : dot (A i ξ) (A j ξ) = m i j := by
    rw [hs j,dot,← table_joint A B ξ i j (hA i),ht]
    rfl
  have hdiag (i) : dot ξ (A i ξ) = m i i := (projected (hA i) hx).2.symm.trans (e i i)
  have h := affine_residual r (-a) (fun _ => 1) (by simpa only [one_smul] using hsum)
    ξ hx (fun i => A i ξ) (δ := 0) le_rfl (by simp [hdiag]) (by simp [e])
  have hz : (-a) • ξ + ∑ i, A i ξ = 0 := by
    apply norm_le_zero_iff.mp
    simpa only [one_smul,Real.sqrt_zero,mul_zero] using h
  simp only [map_sub,map_sum,sub_apply,_root_.sum_apply,real_apply,map_one,one_apply_eq_self]
  rw [sub_eq_zero]
  exact eq_of_sub_eq_zero (by rw [sub_eq_neg_add]; simpa only [A,neg_smul] using hz)

theorem irrational_source :
    ∃ (m : Moments (Fin 5)) (r : NormalTracialRealization m),
      MatrixApproximable m ∧
      (-((5+Real.sqrt 5)/2)) • (1 : r.algebra.toStarSubalgebra) + ∑ i, r.projections i = 0 ∧
      binaryTable m ∉ Qs (Fin 5) := by
  let a : ℝ := (5+Real.sqrt 5)/2
  have hi : Irrational a := by
    have hs : Irrational (Real.sqrt 5) := by simpa using (show Nat.Prime 5 by decide).irrational_sqrt
    simpa [a] using (hs.natCast_add 5).div_natCast (m := 2) (by decide)
  obtain ⟨m,hm,hd,hh⟩ := FiveFrame.limit_moments
  have hq : binaryTable m ∈ Qa _ := matrixApproximable_mem_quantum_closure hm
  have htr : m ∈ D 5 := commuting_synchronous_normal_moments (qa_subset_qc hq) (binary_sync m)
  obtain ⟨r⟩ := htr
  have hs : (-a) • (1 : r.algebra.toStarSubalgebra) + ∑ i, r.projections i = 0 := by
    rw [scalar_sum_of_variance_zero r hd hh,Complex.coe_smul,neg_smul,show FiveFrame.golden = a from rfl,neg_add_cancel]
  exact ⟨m,r,hm,hs,spatial_scalar_sum r hs hi⟩

theorem three_of_split {m : Moments (Fin 5)} (hf : Cqc 4 ⊆ Cq 4)
    (hp : splitTable (binaryTable m) ∈ Qc (Fin 4))
    (hn : splitTable (binaryTable m) ∉ Q (Fin 4)) :
    ThreeSynchronous (splitTable (binaryTable m)) := by
  let p := splitTable (binaryTable m)
  have h (i : Fin 3) : disagree p i.castSucc = 0 := by
    have he : bList i.castSucc = aList i.castSucc :=
      if_neg (Fin.castSucc_ne_last i)
    simp only [p,disagree,splitTable,he,binaryTable,sub_self,add_zero]
  refine ⟨h,?_⟩
  by_contra! h0
  apply hn
  apply (hf (show p ∈ Cqc 4 from ⟨hp,?_⟩)).1
  have he (i : Fin 4) : disagree p i ≤ 0 := by
    cases i using Fin.lastCases with
    | last => exact h0
    | cast i => exact (h i).le
  intro i a b hab
  have ht := he i
  unfold disagree at ht
  have hq : p ∈ Qc (Fin 4) := hp
  cases a <;> cases b
  · exact (hab rfl).elim
  · linarith only [qc_nonneg hq i i true false,qc_nonneg hq i i false true,ht]
  · linarith only [qc_nonneg hq i i true false,qc_nonneg hq i i false true,ht]
  · exact (hab rfl).elim

theorem middle_witness (hf : Cqc 4 ⊆ Cq 4) :
    ∃ p ∈ Qa (Fin 4), p ∉ Qs (Fin 4) ∧ ThreeSynchronous p := by
  obtain ⟨m,r,hm,hs,hn⟩ := irrational_source
  have he := proposition_7_5 (k := 3) r (-((5 + Real.sqrt 5)/2)) (fun _ => 1)
    one_ne_zero one_ne_zero (by simpa only [one_smul] using hs)
  have hq := split_qa (k := 3) (matrixApproximable_mem_quantum_closure hm)
  have h := mt he.2.1.mp hn
  exact ⟨_,hq,h,three_of_split hf (qa_subset_qc hq) (fun hp => h (q_subset_qs hp))⟩

end SynchronousBinary.Tsirelson.Binary
