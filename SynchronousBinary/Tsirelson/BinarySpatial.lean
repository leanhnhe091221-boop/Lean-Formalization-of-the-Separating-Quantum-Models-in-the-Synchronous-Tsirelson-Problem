import SynchronousBinary.Tsirelson.BinaryModels
import SynchronousBinary.FiniteTensorCommuting
import SynchronousBinary.ApproximateSynchrony

/-! Local representations on the completed tensor product and probability coordinates. -/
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

def onA (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    (H →L[ℂ] H) →⋆ₐ[ℂ] (Joint H K →L[ℂ] Joint H K) where
  toFun P := completedSpatial P 1
  map_one' := completedSpatial_one
  map_zero' := by simp [completedSpatial]
  map_add' P Q := by simp only [completedSpatial,TensorProduct.mapL_add_left,map_add]
  map_mul' P Q := by simpa only [one_mul] using
    completedSpatial_mul P Q (1 : K →L[ℂ] K) 1
  map_star' P := by simpa only [star_one] using completedSpatial_star P (1 : K →L[ℂ] K)
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    simpa only [completedSpatial,TensorProduct.mapL_smul_left,map_smul] using
      congrArg (z • ·) (completedSpatial_one (H := H) (K := K))

def onB (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (K →L[ℂ] K) →⋆ₐ[ℂ] (Joint H K →L[ℂ] Joint H K) where
  toFun P := completedSpatial 1 P
  map_one' := completedSpatial_one
  map_zero' := by simp [completedSpatial]
  map_add' P Q := by simp only [completedSpatial,TensorProduct.mapL_add_right,map_add]
  map_mul' P Q := by simpa only [one_mul] using
    completedSpatial_mul (1 : H →L[ℂ] H) 1 P Q
  map_star' P := by simpa only [star_one] using completedSpatial_star (1 : H →L[ℂ] H) P
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    simpa only [completedSpatial,TensorProduct.mapL_smul_right,map_smul] using
      congrArg (z • ·) (completedSpatial_one (H := H) (K := K))

theorem onA_mul_onB (P : H →L[ℂ] H) (R : K →L[ℂ] K) :
    onA K P * onB H R = completedSpatial P R := by
  change completedSpatial P 1 * completedSpatial 1 R = _
  rw [← completedSpatial_mul,mul_one,one_mul]

theorem across (P : H →L[ℂ] H) (R : K →L[ℂ] K) : Commute (onA K P) (onB H R) := by
  change onA K P * onB H R = completedSpatial 1 R * completedSpatial P 1
  rw [onA_mul_onB,← completedSpatial_mul,mul_one,one_mul]

theorem spatial_eq (E : ι → H →L[ℂ] H) (F : ι → K →L[ℂ] K) (ξ : Joint H K) :
    spatialTable E F ξ = table (fun i => onA K (E i)) (fun j => onB H (F j)) ξ := by
  funext i j a b
  have hE : outcome (onA K (E i)) a = onA K (outcome (E i) a) := by
    cases a <;> simp [outcome]
  have hF : outcome (onB H (F j)) b = onB H (outcome (F j) b) := by
    cases b <;> simp [outcome]
  simp only [table,spatialTable,hE,hF,onA_mul_onB]

theorem spatial_coe {d e : ℕ} (E : ι → LocalSpace d →L[ℂ] LocalSpace d)
    (F : ι → LocalSpace e →L[ℂ] LocalSpace e) (x : BipartiteSpace d e) :
    spatialTable E F (x : Joint (LocalSpace d) (LocalSpace e)) = tensorTable E F x := by
  funext i j a b
  simp only [spatialTable, tensorTable, completedSpatial_coe, UniformSpace.Completion.inner_coe]

theorem q_subset_qs : Q ι ⊆ Qs ι := by
  rintro _ ⟨d,e,_,_,E,F,x,hE,hF,hx,rfl⟩
  exact ⟨LocalSpace d, LocalSpace e, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, E,F,x,hE,hF,
    (UniformSpace.Completion.norm_coe _).trans hx,spatial_coe _ _ _⟩

theorem qs_subset_qc : Qs ι ⊆ Qc ι := by
  rintro _ ⟨H,K,h₁,h₂,h₃,h₄,h₅,h₆,E,F,x,hE,hF,hx,rfl⟩
  refine ⟨Joint H K,inferInstance,inferInstance,inferInstance,
    fun i => onA K (E i),fun j => onB H (F j),x,hx,
    fun i => (hE i).map _,fun j => (hF j).map _, fun i j => across _ _,(spatial_eq _ _ _).symm⟩

section
variable (E F : ι → H →L[ℂ] H) (x : H) (i j : ι)

omit [CompleteSpace H] in
lemma alice_table : alice (table E F x) i j = (inner ℂ x (E i x)).re := by
  simp [alice, table, outcome, mul_sub, inner_sub_right]

omit [CompleteSpace H] in
lemma bob_table : bob (table E F x) i j = (inner ℂ x (F j x)).re := by
  simp [bob, table, outcome, sub_mul, inner_sub_right]

lemma table_joint (he : IsStarProjection (E i)) :
    table E F x i j true true = (inner ℂ (E i x) (F j x)).re := by
  exact congrArg Complex.re (((ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mp
    he).isSymmetric x (F j x)).symm)

lemma table_nonneg (he : IsStarProjection (E i)) (hf : IsStarProjection (F j))
    (hc : Commute (E i) (F j)) (a b : Bool) : 0 ≤ table E F x i j a b := by
  have ho : Commute (outcome (E i) a) (outcome (F j) b) := by
    cases a <;> cases b <;> simp only [outcome, Bool.false_eq_true, ↓reduceIte]
    · exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right hc)
    · exact (Commute.one_left _).sub_left hc
    · exact (Commute.one_right _).sub_right hc
    · exact hc
  exact ((vectorState x).map_nonneg (ho.mul_nonneg (outcome_projection _ he a).nonneg
    (outcome_projection _ hf b).nonneg)).1

omit [CompleteSpace H] in
lemma table_sum (hx : ‖x‖ = 1) : ∑ a, ∑ b, table E F x i j a b = 1 := by
  simp [table,outcome,sub_mul,mul_sub,inner_sub_right,
    inner_self_eq_norm_sq_to_K,hx]

end
theorem qc_nonneg {p : Table ι} (hp : p ∈ Qc ι) (i j : ι) (a b : Bool) :
    0 ≤ p i j a b := by
  obtain ⟨H,_,_,_,E,F,x,_,he,hf,hc,rfl⟩ := hp
  exact table_nonneg E F x i j (he i) (hf j) (hc i j) a b

theorem qc_sum {p : Table ι} (hp : p ∈ Qc ι) (i j : ι) :
    ∑ a, ∑ b, p i j a b = 1 := by
  obtain ⟨H,_,_,_,E,F,x,hx,_,_,_,rfl⟩ := hp
  exact table_sum E F x i j hx

theorem qc_le_one {p : Table ι} (hp : p ∈ Qc ι) (i j : ι) (a b : Bool) :
    p i j a b ≤ 1 := by
  rw [← qc_sum hp i j]
  exact (Finset.single_le_sum (f := p i j a) (fun b _ => qc_nonneg hp i j a b)
    (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, p i j a b)
    (fun a _ => Finset.sum_nonneg (fun b _ => qc_nonneg hp i j a b)) (Finset.mem_univ a))

end SynchronousBinary.Tsirelson.Binary
