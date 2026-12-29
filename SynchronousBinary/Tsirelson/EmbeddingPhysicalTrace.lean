import SynchronousBinary.Tsirelson.EmbeddingVelocity

/-! §12.2. The threshold score of a physical tuple is independent
of its multiplicity and of the chosen system of matrix units. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Response
open MatrixAnalysis Rigid Rigid.LinearRepair GlobalCritical
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {n : ℕ} {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (cyc : ∀ x y, τ (x*y) = τ (y*x)) (hτ : τ 1 = 1)
    {F : Site n → Site n → A} (hf : Rigid.MatrixUnits F)

theorem physical_units (n : ℕ) :
    Rigid.MatrixUnits (n := n) (fun i j => Matrix.single i j (1:ℂ)) := by
  constructor
  · intro i j k l
    split_ifs with h
    · subst k
      simp [Matrix.single_mul_single_same]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ h]
  · intro i j
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,star_one]
  · exact Matrix.sum_single_one

def physicalMatrix : Rigid.Mat n →⋆ₐ[ℝ] CMatrix (2*n+1) := ampHom (physical_units n)

theorem physicalMatrix_apply (M : Mat n) (i j : Site n) :
    physicalMatrix M i j = (M i j : ℂ) := by
  simp [physicalMatrix,ampHom_apply,Rigid.amplify,Matrix.sum_apply,ite_and,
    Matrix.single,Complex.real_smul]

include cyc hτ hf in
omit [StarOrderedRing A] in
theorem physical_unit_trace (i j : Site n) :
    τ (F i j) = if i = j then ((2*n+1:ℕ):ℂ)⁻¹ else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,← one_div,eq_div_iff (by positivity : ((2*n+1:ℕ):ℂ) ≠ 0)]
    have he (l : Site n) : τ (F l l) = τ (F i i) := by
      simpa only [hf.mul,if_true] using cyc (F l i) (F i l)
    have h := congrArg τ hf.sum
    simp only [map_sum,hτ,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    rwa [mul_comm]
  · simpa only [hf.mul,if_true,if_neg h,if_neg (Ne.symm h),map_zero] using cyc (F i i) (F i j)

include cyc hτ in
omit [StarOrderedRing A] in
theorem physical_trace (M : Mat n) :
    τ (ampHom hf M) = (matrixTrace (2*n+1)) (physicalMatrix M) := by
  have h (i j : Site n) : τ (F i j) =
      matrixTrace (2*n+1) (Matrix.single i j 1) := by
    rw [physical_unit_trace τ cyc hτ hf]
    symm
    exact physical_unit_trace _ (fun X Y => by rw [matrixTrace_eq,matrixTrace_eq,normalizedTrace_mul_comm])
      (by rw [matrixTrace_eq,normalizedTrace_one]) (physical_units n) i j
  simp only [physicalMatrix,ampHom_apply,Rigid.amplify,map_sum,←Complex.coe_smul,map_smul,h]

include cyc hτ in
omit [StarOrderedRing A] in
theorem physical_threshold (q : Objective) (R : Fin 4 → Mat n)
    (hr : ∀ i, IsStarProjection (R i)) :
    Threshold.thresholdScore τ q.C q.b q.a q.y (fun i => ampHom hf (R i)) =
      q.finite (fun i => physicalMatrix (R i)) := by
  have hs : IsSelfAdjoint (∑ i, R i) := by
    simp only [IsSelfAdjoint,star_sum,fun i => (hr i).isSelfAdjoint.star_eq]
  have hc (y : ℝ) :
      τ ((∑ i, ampHom hf (R i)) - y • (1:A))⁺ =
      matrixTrace (2*n+1) ((∑ i, physicalMatrix (R i)) - y • (1 : CMatrix (2*n+1)))⁺ := by
    rw [← map_sum,← map_sum,Threshold.shifted_positive_eq _ (hs.map (ampHom hf)),
      Threshold.shifted_positive_eq _ (hs.map physicalMatrix), ← amp_cfc hf _ _ hs,
      physical_trace τ cyc hτ hf]
    exact congrArg _ (amp_cfc (physical_units n) _ _ hs)
  simp only [Objective.finite,Threshold.thresholdScore,Threshold.baseScore,Threshold.penalty,hc,
    ← map_mul,physical_trace τ cyc hτ hf]

/-- Apply the physical stability estimate at every multiplicity.
The hypothesis on the original cost is in the unamplified physical size. -/
theorem stable_velocity {k : ℕ} (hk : 0 < k) (q : Objective)
    (R : Fin 4 → Mat n) (hr : ∀ i, IsStarProjection (R i))
    {D : GlobalCritical.Data} {c t a : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hst : Stable n D R c) (hcont : ContinuousOn D.f SmoothTrace.Interval)
    (f : ℝ → ℝ) (hlip : ∀ x y, |f x - f y| ≤ 3*t*|x-y|)
    (hbridge : ∀ P : Fin 4 → CMatrix ((2*n+1)*k), Projections P →
      |q.finite P - (D.energy (matrixTrace _) P +
        (matrixTrace _ (cfc f (∑ i, P i))).re + a)| ≤ t^2)
    {E : Site n → Site n → CMatrix ((2*n+1)*k)} (hE : Rigid.MatrixUnits E)
    (P : Fin 4 → CMatrix ((2*n+1)*k)) (hp : Projections P)
    (hnear : q.finite P ≤ q.finite (fun i => physicalMatrix (R i)) + t^2) :
    ∃ T : Fin 4 → CMatrix ((2*n+1)*k), Projections T ∧ q.finite T = q.finite P ∧
      dist₁ (matrixTrace _) T (fun i => ampHom hE (R i)) ≤ velocityConstant c * t := by
  let m := (2*n+1)*k
  have hm : 0 < m := by unfold m; positivity
  let : NeZero m := ⟨hm.ne'⟩
  let τ := matrixTrace m
  have h1 : τ 1 = 1 := by unfold τ; rw [matrixTrace_eq,normalizedTrace_one]
  have hcyc : ∀ x y, τ (x*y) = τ (y*x) := by
    intro x y
    unfold τ
    rw [matrixTrace_eq,matrixTrace_eq,normalizedTrace_mul_comm]
  have hco := hst (CMatrix m) τ (repairable_matrix m) E hE
  have hr' : Projections (fun i => ampHom hE (R i)) := fun i => (hr i).map (ampHom hE)
  rw [← physical_threshold τ hcyc h1 hE q R hr] at hnear
  obtain ⟨u,hu,hcost,hbound⟩ := velocity τ hcyc h1 hc ht q hr' hco
    (D.invariant τ hcyc hcont) f hlip hbridge P hp hnear
  exact ⟨GlobalCritical.rotate u P,hu,hcost,hbound⟩

end SynchronousBinary.Tsirelson.Response
