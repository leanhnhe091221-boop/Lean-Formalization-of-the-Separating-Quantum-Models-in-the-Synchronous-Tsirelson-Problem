import SynchronousBinary.Eight.Clocks.ClockSubspaceIsometry

/-! Norm comparisons and the small-jump estimate on the partition subspace. -/
noncomputable section
namespace SynchronousBinary.ClockSubspace
open ClockCoordinates
variable {I J H : Type*} [Fintype I] [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma norm_sub_sq_le (v w : H) : ‖v-w‖^2 ≤ 2*‖v‖^2+2*‖w‖^2 := by
  have ht := norm_sub_le v w
  have hn := norm_nonneg (v-w)
  nlinarith [sq_nonneg (‖v‖-‖w‖),norm_nonneg v,norm_nonneg w]

lemma horizontal_norm_sq_le (u : Space I H) : (∑ i, ‖u (Sum.inl i)‖^2) ≤ ‖u‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma permutation_difference_bound (π : I ≃ I) (v : I → H) :
    (∑ i, ‖v (π i)-v i‖^2) ≤ 4*∑ i, ‖v i‖^2 := by
  calc
    _ ≤ ∑ i, (2*‖v (π i)‖^2+2*‖v i‖^2) :=
      Finset.sum_le_sum (fun _ _ => norm_sub_sq_le _ _)
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,π.sum_comp (fun i => ‖v i‖^2)]; ring

lemma small_jump_bound (p : I → J) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (π : I ≃ I)
    (a : ℝ) (ha : 0 ≤ a) (hstart : ∀ i, p (π i)≠p i → 1-x i ≤ a)
    (u : Space I H) (hu : q x (Equiv.refl I) u=0)
    (hc : ∀ i k, p i=p k → u (Sum.inl i)=u (Sum.inl k)) :
    ‖q x π u‖^2 ≤ 2*a*‖u‖^2 := by
  rw [shifted_kernel_norm x hx hx1 π u hu]
  have hw : (∑ i, (1-x i)*‖u (Sum.inl (π i))-u (Sum.inl i)‖^2) ≤
      a*∑ i, ‖u (Sum.inl (π i))-u (Sum.inl i)‖^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : p (π i)=p i
    · rw [hc _ _ hi,sub_self,norm_zero]; simp
    · exact mul_le_mul_of_nonneg_right (hstart i hi) (sq_nonneg _)
  have hd := permutation_difference_bound π (fun i => u (Sum.inl i))
  have hh := horizontal_norm_sq_le u
  nlinarith [mul_le_mul_of_nonneg_left hd ha,mul_le_mul_of_nonneg_left hh ha]

lemma projection_small_jump_bound (p : I → J) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (π : I ≃ I)
    (a : ℝ) (ha : 0 ≤ a) (hstart : ∀ i, p (π i)≠p i → 1-x i ≤ a)
    (u : Space I H) (hu : projection p x u=u) :
    ‖q x π u‖^2 ≤ 2*a*‖u‖^2 := by
  have he : u=embedding p x ((embedding p x).adjoint u) := hu.symm
  apply small_jump_bound p x hx hx1 π a ha hstart u
  · rw [he]; exact embedding_kernel p x hx hx1 _
  · intro i k hik
    rw [he]
    exact embedding_horizontal_constant p x _ i k hik

lemma kernel_norm_sq (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (u : Space I H) (hu : q x (Equiv.refl I) u=0) :
    ‖u‖^2=∑ i, (1+ClockCoordinates.rho (x i))*‖u (Sum.inl i)‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hr : 0 ≤ ClockCoordinates.rho (x i) := ClockPartition.rho_nonneg _ (hx i) (hx1 i)
  rw [kernel_coordinate x hx hx1 u hu i,norm_smul,norm_neg,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt hr]
  ring

lemma kernel_norm_sq_le (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (u : Space I H) (hu : q x (Equiv.refl I) u=0) :
    ‖u‖^2 ≤ 2*∑ i, ‖u (Sum.inl i)‖^2 := by
  rw [kernel_norm_sq x hx hx1 u hu,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hd : 0 < 1+x i := by linarith [hx i]
  have hr : ClockCoordinates.rho (x i) ≤ 1 := (div_le_one hd).mpr (by linarith [hx i])
  linarith

end SynchronousBinary.ClockSubspace
