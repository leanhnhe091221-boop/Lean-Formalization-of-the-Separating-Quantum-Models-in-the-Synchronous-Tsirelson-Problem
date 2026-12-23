import SynchronousBinary.Eight.Clocks.ClockColumnOperators
import SynchronousBinary.Eight.Clocks.ClockCoefficientBounds

/-! Exact kernel coordinates and the shifted-plane difference norm, including Hilbert multiplicities. -/
noncomputable section
namespace SynchronousBinary.ClockCoordinates
open scoped InnerProduct
variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma q_isStarProjection (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (π : I ≃ I) :
    IsStarProjection (q x π : Space I H →L[ℂ] Space I H) :=
  projection_isStarProjection _ _ π (fun i => coefficients_unit (hx i) (hx1 i))

lemma kernel_row_zero (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (u : Space I H) (hu : q x (Equiv.refl I) u=0) (i : I) :
    (s (x i):ℂ) • u (Sum.inl i)+(c (x i):ℂ) • u (Sum.inr i)=0 := by
  have hz := congrArg (fun v : Space I H => v (Sum.inr i)) hu
  change (c (x i):ℂ) • ((s (x i):ℂ) • u (Sum.inl i)+(c (x i):ℂ) • u (Sum.inr i))=0 at hz
  exact (smul_eq_zero.mp hz).resolve_left (by exact_mod_cast (c_pos (hx i)).ne')

lemma kernel_coordinate (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (u : Space I H) (hu : q x (Equiv.refl I) u=0) (i : I) :
    u (Sum.inr i)=-(Real.sqrt (rho (x i)):ℂ) • u (Sum.inl i) := by
  have hrow := kernel_row_zero x hx u hu i
  have hc : (c (x i):ℂ) ≠ 0 := by exact_mod_cast (c_pos (hx i)).ne'
  have he : (c (x i):ℂ)*(Real.sqrt (rho (x i)):ℂ)=(s (x i):ℂ) := by
    exact_mod_cast c_mul_sqrt_rho (hx i) (hx1 i)
  apply (smul_right_injective H hc)
  dsimp only
  rw [smul_smul,mul_neg,he,neg_smul]
  exact eq_neg_of_add_eq_zero_right hrow

lemma shifted_row_on_kernel (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (π : I ≃ I)
    (u : Space I H) (hu : q x (Equiv.refl I) u=0) (i : I) :
    row (fun j => s (x j)) (fun j => c (x j)) π u i=
      (s (x i):ℂ) • (u (Sum.inl (π i))-u (Sum.inl i)) := by
  have he := eq_neg_of_add_eq_zero_right (kernel_row_zero x hx u hu i)
  rw [row_apply,he,smul_sub,sub_eq_add_neg]

lemma shifted_kernel_norm (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (π : I ≃ I) (u : Space I H) (hu : q x (Equiv.refl I) u=0) :
    ‖q x π u‖^2=(1/2:ℝ)*∑ i, (1-x i)*‖u (Sum.inl (π i))-u (Sum.inl i)‖^2 := by
  rw [q,projection_norm_sq _ _ π (fun i => coefficients_unit (hx i) (hx1 i)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [shifted_row_on_kernel x hx π u hu i,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,s_sq (hx1 i)]
  ring

end SynchronousBinary.ClockCoordinates
