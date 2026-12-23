import SynchronousBinary.Eight.Clocks.ClockSubspaceDefinitions
import SynchronousBinary.Eight.Clocks.ClockPartitionNormalization
import SynchronousBinary.Eight.Clocks.ClockKernel

/-! Hilbert multiplicity version of the explicit normalized partition isometry. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockSubspace
open ClockCoordinates
variable {I J H : Type*} [Fintype I] [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

@[simp] lemma embedding_apply (p : I → J) (x : I → ℝ) (v : Fiber J H) (r : I ⊕ I) :
    embedding p x v r=(ClockPartition.coefficient p x r:ℂ) • v (Sum.elim p p r) := rfl

lemma embedding_norm_sq (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (v : Fiber J H) :
    ‖embedding p x v‖^2=‖v‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,embedding_apply,norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [← Finset.sum_fiberwise Finset.univ (Sum.elim p p)]
  apply Finset.sum_congr rfl
  intro j _
  have he : (∑ r with Sum.elim p p r=j, ClockPartition.coefficient p x r^2)=1 := by
    simpa only [Finset.sum_filter] using ClockPartition.coefficient_fiber_sum p hp x hx hx1 j
  calc
    _ = ∑ r with Sum.elim p p r=j, ClockPartition.coefficient p x r^2*‖v j‖^2 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [(Finset.mem_filter.mp hr).2]
    _ = _ := by rw [← Finset.sum_mul,he,one_mul]

variable [CompleteSpace H]

lemma embedding_adjoint_comp (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    (embedding p x : Fiber J H →L[ℂ] Space I H).adjoint.comp (embedding p x)=1 := by
  apply ((embedding p x : Fiber J H →L[ℂ] Space I H).norm_map_iff_adjoint_comp_self).mp
  intro v
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (embedding_norm_sq p hp x hx hx1 v)

lemma projection_isStarProjection (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    IsStarProjection (projection p x : Space I H →L[ℂ] Space I H) := by
  constructor
  · apply ContinuousLinearMap.ext
    intro u
    have he := congrArg (fun T : Fiber J H →L[ℂ] Fiber J H => T ((embedding p x).adjoint u))
      (embedding_adjoint_comp p hp x hx hx1)
    exact congrArg (embedding p x) he
  · exact ContinuousLinearMap.isSelfAdjoint_iff'.mpr (by simp [projection])

lemma projection_embedding (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (v : Fiber J H) :
    projection p x (embedding p x v)=embedding p x v := by
  have he := congrArg (fun T : Fiber J H →L[ℂ] Fiber J H => T v)
    (embedding_adjoint_comp p hp x hx hx1)
  change embedding p x ((embedding p x).adjoint (embedding p x v))=_
  rw [show (embedding p x).adjoint (embedding p x v)=v from he]

lemma embedding_kernel (p : I → J) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (v : Fiber J H) :
    q x (Equiv.refl I) (embedding p x v)=0 := by
  have hr : row (fun i => s (x i)) (fun i => c (x i)) (Equiv.refl I) (embedding p x v)=0 := by
    ext i
    simp only [row_apply,Equiv.refl_apply,embedding_apply,ClockPartition.coefficient,
      Sum.elim_inl,Sum.elim_inr,Complex.ofReal_mul,Complex.ofReal_neg,smul_smul,← add_smul]
    have he : (c (x i):ℂ)*(Real.sqrt (SynchronousBinary.rho (x i)):ℂ)=(s (x i):ℂ) := by
      exact_mod_cast c_mul_sqrt_rho (hx i) (hx1 i)
    rw [← mul_assoc (c (x i):ℂ),mul_neg,he]
    simp
  rw [q,ClockCoordinates.projection,ContinuousLinearMap.comp_apply,hr,map_zero]

lemma embedding_horizontal_constant (p : I → J) (x : I → ℝ) (v : Fiber J H)
    (i k : I) (hik : p i=p k) :
    embedding p x v (Sum.inl i)=embedding p x v (Sum.inl k) := by
  simp only [embedding_apply,ClockPartition.coefficient,Sum.elim_inl,hik]

end SynchronousBinary.ClockSubspace
