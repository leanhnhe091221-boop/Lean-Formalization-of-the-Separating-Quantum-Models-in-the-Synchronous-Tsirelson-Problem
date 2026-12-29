import SynchronousBinary.Tsirelson.LocalChartVelocity

/-! The quadratic coefficient is the tracial amplification of the real Hessian. -/

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open AppendixB SynchronousBinary.Tsirelson.Physical

variable {V : Type} [CStarAlgebra V] {E : Ix → Ix → V}

private theorem reorder {α β : Type} [Fintype α] [Fintype β]
    (f : α → β → β → ℝ) :
    (∑ i, ∑ a, ∑ b, f i a b) = ∑ a, ∑ b, ∑ i, f i a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem reorder₂ {α β : Type} [Fintype α] [Fintype β]
    (f : α → α → β → β → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  simp_rw [show ∀ i, (∑ j, ∑ a, ∑ b, f i j a b) = ∑ a, ∑ b, ∑ j, f i j a b from
    fun i => reorder (f i)]
  exact reorder (fun i a b => ∑ j, f i j a b)

private theorem symmetrize (F P : EntryForm) (hp : ∀ a b, P a b = P b a) :
    (∑ a, ∑ b, (F a b + F b a) / 2 * P a b) = ∑ a, ∑ b, F a b * P a b := by
  have he : (∑ a, ∑ b, F b a * P a b) = ∑ a, ∑ b, F a b * P a b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by rw [hp b a]
  simp only [div_mul_eq_mul_div,add_mul,← Finset.sum_div, Finset.sum_add_distrib,he]
  ring

namespace Coords
variable (d : Coords E) [PartialOrder V] (θ : V →ₚ[ℂ] ℂ) (cyc : ∀ X Y, θ (X*Y) = θ (Y*X))
include cyc

theorem quadratic (K : Moments (Fin 4)) (s : Fin 4 → Mat5) (L : Mat5)
    (v : Fin 4 → Mat5 →ₗ[ℝ] Mat5) (X : V) :
    (∑ i, ∑ j, K i j * (θ (d.vel v X i * d.vel v X j)).re) -
      (∑ i, (θ (d.base (chartResidual K s L i) * d.base (s i) *
        (d.vel v X i * d.vel v X i))).re) =
      amplified (chartForm K s L v) θ.toLinearMap (units E X) := by
  let P : EntryForm := fun a b => (θ (units E X a.1 a.2 * units E X b.1 b.2)).re
  have hp (a b) : P a b = P b a := congrArg Complex.re (cyc _ _)
  let F : EntryForm := fun a b => hessian K s L (entryVelocity v a) (entryVelocity v b)
  change _ = (∑ a, ∑ b, (F a b + F b a) / 2 * P a b) / 5
  rw [symmetrize F P hp]
  simp only [d.base_mul,d.vel_pair θ cyc,d.vel_triple θ cyc,Finset.mul_sum]
  rw [reorder₂, reorder, ← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [F,hessian,P,sub_mul,sub_div,Finset.sum_mul,Finset.sum_div,mul_div_assoc,
    mul_assoc]

end Coords
end SynchronousBinary.Tsirelson.Dual.Clusters
