import SynchronousBinary.Shared.Correlations.CommutingStrategyWords

/-! Recover all four answer probabilities from the actual synchronous strategy moments. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.CommutingStrategy
open FourWordSpan TracialWords
open scoped ComplexOrder

lemma projection_table_identity {ι A : Type*} [Ring A] [Algebra ℂ A]
    (τ : A →ₗ[ℂ] ℂ) (hτ : τ 1=1) (P : ι → A) (hP : ∀ i, P i*P i=P i)
    (i j : ι) (a b : Bool) :
    (τ (outcome (P i) a*outcome (P j) b)).re=
      binaryTable (fun i j => (τ (P i*P j)).re) i j a b := by
  cases a <;> cases b <;>
    simp [outcome,binaryTable,mul_sub,sub_mul,map_sub,hτ,hP,Complex.sub_re]; ring

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma table_eq_binaryTable (E F : ι → H →L[ℂ] H) (Ω : H) (hΩ : ‖Ω‖=1)
    (hE : ∀ i, IsStarProjection (E i)) (hs : ∀ i, E i Ω=F i Ω) :
    table E F Ω=binaryTable (fun i j => (vectorState Ω (E i*E j)).re) := by
  funext i j a b
  have hv : outcome (F j) b Ω=outcome (E j) b Ω := by
    cases b <;> simp [outcome,hs j]
  change (inner ℂ Ω (outcome (E i) a (outcome (F j) b Ω))).re=_
  rw [hv]
  exact projection_table_identity (vectorState Ω).toLinearMap (vectorState_one Ω hΩ) E
    (fun i => (hE i).isIdempotentElem.eq) i j a b

end SynchronousBinary.CommutingStrategy
