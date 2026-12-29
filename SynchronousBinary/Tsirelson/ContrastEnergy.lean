import SynchronousBinary.Tsirelson.GlobalCriticalScore

/-! §12.3. A quadratic expansion for bounded and unbounded velocities.
The nonlinear spectral remainder is estimated independently, so it suffices
to retain the first derivative of the spectral potential at the anchor. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : B →ₚ[ℂ] ℂ)
namespace Data
variable (D : Data)

def bilin (R U V : Fin 4 → B) : ℝ :=
  (τ ((∑ i, U i) * (∑ i, V i))).re +
    (∑ i, ∑ j, D.c i j * (τ (U i * V j)).re) +
    ∑ i, (τ (D.grad R i * (1-R i-R i) * (U i * V i + V i * U i))).re

theorem stationary_energy (cyc : ∀ x y, τ (x*y) = τ (y*x))
    (hs : ∀ i j, D.c i j = D.c j i) (P R : Fin 4 → B)
    (hp : Projections P) (hr : Projections R) (hc : ∀ i, Commute (D.grad R i) (R i)) :
    D.energy τ P - D.energy τ R =
      D.bilin τ R (P-R) (P-R) / 2 + D.tail τ P R := by
  rw [D.expansion τ cyc hs P R hp hr]
  have hx : IsSelfAdjoint ((∑ i, P i) - ∑ i, R i) := (sum_sa hp).sub (sum_sa hr)
  have h₁ := SmoothTrace.gnssq τ ((∑ i, P i) - ∑ i, R i)
  rw [hx.star_eq] at h₁
  have h₂ (i : Fin 4) := trace_first_identity τ cyc (hp i) (hr i) (hc i)
  simp only [bilin,Pi.sub_apply,quad,Finset.sum_sub_distrib,mul_add,map_add,
    Complex.add_re,Finset.sum_add_distrib,h₂]
  change two τ ((∑ i, P i) - ∑ i, R i) ^ 2 = (τ _).re at h₁
  rw [h₁]
  ring

omit [StarOrderedRing B] in
theorem bilin_symm (cyc : ∀ x y, τ (x*y) = τ (y*x))
    (hs : ∀ i j, D.c i j = D.c j i) (R U V : Fin 4 → B) :
    D.bilin τ R U V = D.bilin τ R V U := by
  have h₁ : (∑ i, ∑ j, D.c i j * (τ (U i * V j)).re) =
      ∑ i, ∑ j, D.c i j * (τ (V i * U j)).re := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hs i j,cyc]
  unfold bilin
  rw [h₁,cyc (∑ i, U i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm (U i * V i)]

omit [StarOrderedRing B] in
theorem bilin_sub (R U V W : Fin 4 → B) :
    D.bilin τ R (U - V) W = D.bilin τ R U W - D.bilin τ R V W := by
  have eq (a b c d : B) : a-b+(c-d) = a+c-(b+d) := by abel
  simp only [bilin,Pi.sub_apply,Finset.sum_sub_distrib,sub_mul,mul_sub,eq,map_sub,
    Complex.sub_re]
  ring

omit [StarOrderedRing B] in
theorem bilin_smul (R U V : Fin 4 → B) (t : ℝ) :
    D.bilin τ R (t • U) V = t * D.bilin τ R U V := by
  have eq (a b : B) : t • a + t • b = t • (a+b) := (smul_add _ _ _).symm
  simp only [bilin,Pi.smul_apply,← Finset.smul_sum,smul_mul_assoc,mul_smul_comm,eq,real_smul,
    mul_add,Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [StarOrderedRing B] in
theorem bilin_square_sub (cyc : ∀ x y, τ (x*y) = τ (y*x))
    (hs : ∀ i j, D.c i j = D.c j i) (R U V : Fin 4 → B) :
    D.bilin τ R (U - V) (U - V) =
      D.bilin τ R U U - 2 * D.bilin τ R V U + D.bilin τ R V V := by
  rw [bilin_sub, D.bilin_symm τ cyc hs R U, D.bilin_symm τ cyc hs R V,
    bilin_sub,bilin_sub,D.bilin_symm τ cyc hs R U V]
  ring

omit [StarOrderedRing B] in
theorem bilin_square_smul (cyc : ∀ x y, τ (x*y) = τ (y*x))
    (hs : ∀ i j, D.c i j = D.c j i) (R U : Fin 4 → B) (t : ℝ) :
    D.bilin τ R (t • U) (t • U) = t^2 * D.bilin τ R U U := by
  rw [bilin_smul, D.bilin_symm τ cyc hs R U,bilin_smul]
  ring

end Data
end SynchronousBinary.Tsirelson.GlobalCritical

