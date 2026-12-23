import SynchronousBinary.Eight.Clocks.ClockScalarData
import SynchronousBinary.Eight.Clocks.ClockSixMomentDefinitions
import SynchronousBinary.Eight.Clocks.ClockDiagonalCoefficient

/-! The horizontal and vertical clock operators, and hence the Hamiltonian,
are linear combinations of the first five raw clock projections. -/
noncomputable section
namespace SynchronousBinary.ClockScalar
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem A_from_six (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0)) (i₀ : I) :
    A x (Equiv.refl I)=allSix x π e i₀ 2-allSix x π e i₀ 3-
      (allSix x π e i₀ 0-allSix x π e i₀ 1)+(r:ℂ) • allSix x π e i₀ 4 := by
  change A x (Equiv.refl I)=(p x π-q x π)-(p x (Equiv.refl I)-q x (Equiv.refl I))+(r:ℂ) • B e
  rw [difference x π hx hx1,difference x _ hx hx1,recurrence x π e r hrec]
  module

theorem Y_from_six (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0)) (i₀ : I) :
    Y x=allSix x π e i₀ 2-allSix x π e i₀ 3-
      (2:ℂ) • (allSix x π e i₀ 0-allSix x π e i₀ 1)+(r:ℂ) • allSix x π e i₀ 4 := by
  change Y x=(p x π-q x π)-(2:ℂ) • (p x (Equiv.refl I)-q x (Equiv.refl I))+(r:ℂ) • B e
  rw [difference x π hx hx1,difference x _ hx hx1,recurrence x π e r hrec]
  module

theorem matched_clock_reconstructed_pairings
    {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (Φ : Matrix (I ⊕ I) (I ⊕ I) ℂ →ₐ[ℂ] A)
    (Ψ : Matrix (I ⊕ I) (I ⊕ I) ℂ →ₐ[ℂ] B)
    (T : A →ₗ[ℂ] ℂ) (U : B →ₗ[ℂ] ℂ) (G : A) (F : B)
    (x : I → ℝ) (π : I ≃ I) (e : I → Bool) (r : ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (hrec : ∀ i, x (π.symm i)=2*x i-r*(if e i then 1 else 0)) (i₀ : I)
    (hmatch : ∀ i : Fin 6, T (Φ (allSix x π e i₀ i)*G)=U (Ψ (allSix x π e i₀ i)*F)) :
    T (Φ (ClockScalar.A x (Equiv.refl I))*G)=U (Ψ (ClockScalar.A x (Equiv.refl I))*F) ∧
    T (Φ (Y x)*G)=U (Ψ (Y x)*F) ∧
    ∀ γ : ℝ, T (Φ (ClockTrace.hamiltonian γ x)*G)=U (Ψ (ClockTrace.hamiltonian γ x)*F) := by
  have hA : T (Φ (ClockScalar.A x (Equiv.refl I))*G)=U (Ψ (ClockScalar.A x (Equiv.refl I))*F) := by
    rw [A_from_six x π e r hx hx1 hrec i₀]
    simp only [map_add,map_sub,map_smul,add_mul,sub_mul,smul_mul_assoc,hmatch]
  have hY : T (Φ (Y x)*G)=U (Ψ (Y x)*F) := by
    rw [Y_from_six x π e r hx hx1 hrec i₀]
    simp only [map_add,map_sub,map_smul,add_mul,sub_mul,smul_mul_assoc,hmatch]
  refine ⟨hA,hY,?_⟩
  intro γ
  rw [ClockTrace.hamiltonian_eq_clock]
  rw [←Complex.coe_smul γ (ClockScalar.A x (Equiv.refl I))]
  simp only [map_sub,map_smul,sub_mul,smul_mul_assoc,hA,hY]

end SynchronousBinary.ClockScalar
