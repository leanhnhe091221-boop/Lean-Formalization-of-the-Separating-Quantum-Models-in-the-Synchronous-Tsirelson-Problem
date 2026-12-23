import SynchronousBinary.Eight.Clocks.ClockKernelCompression

/-! Lemma eight-kernel, with an arbitrary Hilbert multiplicity space and any permutation of planes. -/
noncomputable section
namespace SynchronousBinary.ClockCoordinates

theorem clock_kernel_identities {I H : Type*} [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (π : I ≃ I) :
    IsStarProjection (q x (Equiv.refl I) : Space I H →L[ℂ] Space I H) ∧
    IsStarProjection (q x π : Space I H →L[ℂ] Space I H) ∧
    (∀ u : Space I H, q x (Equiv.refl I) u=0 →
      (∀ i, u (Sum.inr i)=-(Real.sqrt (rho (x i)):ℂ) • u (Sum.inl i)) ∧
      ‖q x π u‖^2=(1/2:ℝ)*∑ i, (1-x i)*‖u (Sum.inl (π i))-u (Sum.inl i)‖^2) ∧
    (1-q x (Equiv.refl I) : Space I H →L[ℂ] Space I H)*horizontal*(1-q x (Equiv.refl I)) =
      (1/2:ℂ) • ((1-q x (Equiv.refl I))*(1+levels x)*(1-q x (Equiv.refl I))) := by
  exact ⟨q_isStarProjection x hx hx1 _,q_isStarProjection x hx hx1 π,
    fun u hu => ⟨kernel_coordinate x hx hx1 u hu,shifted_kernel_norm x hx hx1 π u hu⟩,
    clock_kernel_horizontal_compression x hx hx1⟩

end SynchronousBinary.ClockCoordinates
