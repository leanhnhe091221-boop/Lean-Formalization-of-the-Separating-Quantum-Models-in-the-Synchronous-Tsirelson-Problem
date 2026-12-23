import SynchronousBinary.Eight.Clocks.ClockTraceExhaustion

/-! An actual unitary clock orbit gives a complete finite resolution of the support. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.ClockDynamics
open scoped ComplexOrder
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [Fintype I] [Nonempty I]

theorem clock_orbit_resolution (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (hf : ∀ a, τ (star a*a)=0 → a=0) (hτ : τ 1=1)
    (E F B A₀ X U L : A) (hE : IsStarProjection E) (hF : IsStarProjection F)
    (hEF : E*F=0) (htEF : τ E=τ F) (hB : IsStarProjection B) (hBE : B≤E)
    (hA : IsSelfAdjoint A₀) (hX : 0≤X) (hXE : X≤E) (hc : Commute B X)
    (hUi : star U*U=1) (hUf : U*star U=1) (hUE : Commute U E) (hAU : A₀*U=U*X)
    (r : ℝ) (hr : 1<r) (hrec : X=(2:ℝ) • A₀-r • B)
    (x : ℕ → ℝ) (e : ℕ → Bool) (hx : ∀ n, 0<x n) (hx1 : ∀ n, x n≤1)
    (hscalar : ∀ n, x (n+1)=2*x n-r*(if e n then 1 else 0)) (hx0 : x 0=1)
    (hL : IsStarProjection L) (hLE : L≤E) (hAL : A₀*L=L)
    (htL : τ L=1/(2*Fintype.card I:ℂ))
    (index : I → ℕ) (hinj : Function.Injective (fun i => x (index i))) :
    let Q := fun i => U^(index i)*L*star (U^(index i))
    (∀ i, IsStarProjection (Q i) ∧ Q i≤E ∧ A₀*Q i=x (index i) • Q i ∧
      B*Q i=(if e (index i) then Q i else 0) ∧ τ (Q i)=1/(2*Fintype.card I:ℂ)) ∧
    (∀ i j, i≠j → Q i*Q j=0) ∧ (∑ i, Q i)=E ∧ E+F=1 := by
  let Q := fun i => U^(index i)*L*star (U^(index i))
  have hEL : E*L=L := (hL.le_iff_mul_eq_right hE).mp hLE
  have horbit := clock_eigen_orbit τ hf E B A₀ X U L hE hB hBE hX hXE hc hUE hAU
    r hr hrec x e hx hx1 hscalar hx0 hEL hAL
  have hproj := unitary_orbit_projection τ htr E U L hE hL hEL hUE hUi hUf
  have hAQ (i : I) : A₀*Q i=x (index i) • Q i := by
    change A₀*(U^(index i)*L*star (U^(index i)))=_
    rw [←mul_assoc,(horbit (index i)).2.1,smul_mul_assoc]
  have hBQ (i : I) : B*Q i=(if e (index i) then Q i else 0) := by
    change B*(U^(index i)*L*star (U^(index i)))=_
    rw [←mul_assoc,(horbit (index i)).2.2]
    split_ifs <;> simp_all only [Q,zero_mul]
  have hQ : ∀ i, IsStarProjection (Q i) := fun i => (hproj (index i)).1
  have hQE : ∀ i, Q i≤E := fun i => (hproj (index i)).2.1
  have htQ : ∀ i, τ (Q i)=1/(2*Fintype.card I:ℂ) := fun i => (hproj (index i)).2.2.trans htL
  have horth : ∀ i j, i≠j → Q i*Q j=0 := by
    intro i j hij
    exact eigenprojections_orthogonal A₀ (Q i) (Q j) hA (hQ i) _ _ (fun he => hij (hinj he)) (hAQ i) (hAQ j)
  obtain ⟨hQsum,hEFone,_⟩ := equal_trace_orthogonal_exhaustion τ hf hτ E F hE hF hEF htEF Q hQ hQE horth htQ
  exact ⟨fun i => ⟨hQ i,hQE i,hAQ i,hBQ i,htQ i⟩,horth,hQsum,hEFone⟩

end SynchronousBinary.ClockDynamics
