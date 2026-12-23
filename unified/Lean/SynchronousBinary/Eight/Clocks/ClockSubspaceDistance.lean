import SynchronousBinary.Eight.Clocks.ClockDifferenceBounds

/-! The explicit partition projection minimizes Hilbert distance; kernel errors reduce to horizontal errors. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockSubspace
open ClockCoordinates
variable {I J H : Type*} [Fintype I] [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma adjoint_embedding (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (v : Fiber J H) :
    (embedding p x).adjoint (embedding p x v)=v :=
  congrArg (fun T : Fiber J H →L[ℂ] Fiber J H => T v) (embedding_adjoint_comp p hp x hx hx1)

lemma residual_orthogonal (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (u : Space I H) (v : Fiber J H) :
    inner ℂ (u-projection p x u) (embedding p x v)=0 := by
  rw [← ContinuousLinearMap.adjoint_inner_left,map_sub]
  change inner ℂ ((embedding p x).adjoint u-
    (embedding p x).adjoint (embedding p x ((embedding p x).adjoint u))) v=0
  rw [adjoint_embedding p hp x hx hx1,sub_self,inner_zero_left]

lemma projection_distance_minimal (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (u : Space I H) (v : Fiber J H) :
    ‖u-projection p x u‖^2 ≤ ‖u-embedding p x v‖^2 := by
  have he : u-embedding p x v=(u-projection p x u)+
      embedding p x ((embedding p x).adjoint u-v) := by
    rw [map_sub]
    change u-embedding p x v=(u-embedding p x ((embedding p x).adjoint u))+
      (embedding p x ((embedding p x).adjoint u)-embedding p x v)
    abel
  rw [he]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (residual_orthogonal p hp x hx hx1 u ((embedding p x).adjoint u-v))
  nlinarith [sq_nonneg ‖embedding p x ((embedding p x).adjoint u-v)‖]

lemma exists_embedding_with_horizontal_values (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (w : J → H) :
    ∃ v : Fiber J H, ∀ i, embedding p x v (Sum.inl i)=w (p i) := by
  let v : Fiber J H := WithLp.toLp 2 (fun j => (Real.sqrt (ClockPartition.mass p x j):ℂ) • w j)
  refine ⟨v,fun i => ?_⟩
  change (ClockPartition.scale p x (p i):ℂ) • ((Real.sqrt (ClockPartition.mass p x (p i)):ℂ) • w (p i))=w (p i)
  have he : ClockPartition.scale p x (p i)*Real.sqrt (ClockPartition.mass p x (p i))=1 :=
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (ClockPartition.mass_pos p hp x hx hx1 _)).ne'
  rw [smul_smul,← Complex.ofReal_mul,he,Complex.ofReal_one,one_smul]

lemma distance_bound_by_horizontal_error (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (u : Space I H)
    (hu : q x (Equiv.refl I) u=0) (w : J → H) :
    ‖u-projection p x u‖^2 ≤ 2*∑ i, ‖u (Sum.inl i)-w (p i)‖^2 := by
  obtain ⟨v,hv⟩ := exists_embedding_with_horizontal_values p hp x hx hx1 w
  have hk : q x (Equiv.refl I) (u-embedding p x v)=0 := by
    rw [map_sub,hu,embedding_kernel p x hx hx1,sub_self]
  calc
    _ ≤ ‖u-embedding p x v‖^2 := projection_distance_minimal p hp x hx hx1 u v
    _ ≤ 2*∑ i, ‖(u-embedding p x v) (Sum.inl i)‖^2 := kernel_norm_sq_le x hx hx1 _ hk
    _ = _ := by simp only [PiLp.sub_apply,hv]

end SynchronousBinary.ClockSubspace
