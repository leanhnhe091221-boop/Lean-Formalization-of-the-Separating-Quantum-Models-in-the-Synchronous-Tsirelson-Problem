import SynchronousBinary.Tsirelson.GlobalCriticalFirst
import SynchronousBinary.Tsirelson.GlobalCriticalAbsorb

/-! Lemma 12.2. Exact ambient expansion of a smooth score on four
projections, including both the quadratic bias and a spectral function
of the sum. All traces are normalized at the caller's discretion. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : B →ₚ[ℂ] ℂ)
open SmoothTrace

structure Data where
  z : ℝ
  b : Fin 4 → ℝ
  c : Moments (Fin 4)
  f : ℝ → ℝ
  g : ℝ → ℝ

namespace Data
variable (D : Data)

def residual (P : Fin 4 → B) := (∑ i, P i) - D.z • (1:B)

def quad (P : Fin 4 → B) := ∑ i, ∑ j, D.c i j * (τ (P i * P j)).re

def energy (P : Fin 4 → B) :=
  (τ (D.residual P * D.residual P)).re / 2 +
    (∑ i, D.b i * (τ (P i)).re) + D.quad τ P / 2 + (τ (cfc D.f (∑ i, P i))).re

def grad (R : Fin 4 → B) (i : Fin 4) :=
  D.residual R + D.b i • (1:B) + (∑ j, D.c i j • R j) + cfc D.g (∑ j, R j)

def tail (P R : Fin 4 → B) :=
  (τ (cfc D.f (∑ i, P i) - cfc D.f (∑ i, R i) -
    cfc D.g (∑ i, R i) * ((∑ i, P i) - ∑ i, R i))).re

structure Regular (δ : ℝ) : Prop where
  symm : ∀ i j, D.c i j = D.c j i
  small : ∀ i j, |D.c i j| ≤ δ
  cf : ContinuousOn D.f Interval
  cg : ContinuousOn D.g Interval
  remainder : ∀ s ∈ Interval, ∀ t ∈ Interval,
    |D.f t - D.f s - D.g s * (t-s)| ≤ δ * (t-s)^2

omit [StarOrderedRing B] in
lemma real_smul (x : B) (r : ℝ) : (τ (r • x)).re = r*(τ x).re := by
  rw [← Complex.coe_smul,map_smul,smul_eq_mul,Complex.re_ofReal_mul]

omit [PartialOrder B] [StarOrderedRing B] in
lemma sum_sa {P : Fin 4 → B} (hp : Projections P) :
    IsSelfAdjoint (∑ i, P i) := by
  simp only [IsSelfAdjoint,star_sum,(hp _).isSelfAdjoint.star_eq]

lemma sum_spectrum {P : Fin 4 → B} (hp : Projections P) :
    spectrum ℝ (∑ i, P i) ⊆ Interval := by
  have h : 0 ≤ ∑ i, P i := Finset.sum_nonneg fun i _ => (hp i).nonneg
  intro t ht
  refine ⟨spectrum_nonneg_of_nonneg h ht,?_⟩
  apply (le_algebraMap_iff_spectrum_le (R := ℝ) h.isSelfAdjoint).mp _ t ht
  have h₁ : (∑ i, P i) ≤ ∑ _ : Fin 4, (1:B) := Finset.sum_le_sum fun i _ => (hp i).le_one
  simpa [map_ofNat] using h₁

lemma invariant (cyc : ∀ x y, τ (x*y) = τ (y*x)) (hf : ContinuousOn D.f Interval) :
    Invariant (D.energy τ) := by
  intro P hp u
  have hs : (∑ i, rotate u P i) = act u (∑ i, P i) := by
    simp only [rotate,act,Finset.mul_sum,Finset.sum_mul]
  have hr : D.residual (rotate u P) = act u (D.residual P) := by
    rw [residual,residual,hs,act_sub]
    simp only [act, mul_smul_comm, smul_mul_assoc,mul_one,u.property.2]
  have hc : τ (cfc D.f (act u (∑ i, P i))) = τ (cfc D.f (∑ i, P i)) :=
    SmoothTrace.conjugate τ cyc u _ _ (sum_sa hp) (hf.mono (sum_spectrum hp))
  rw [energy,energy,hr,hs,hc]
  simp only [quad,rotate,← act_mul, trace_act τ cyc]

omit [StarOrderedRing B] in
lemma quad_expand (cyc : ∀ x y, τ (x*y) = τ (y*x))
    (hs : ∀ i j, D.c i j = D.c j i) (P R : Fin 4 → B) :
    D.quad τ P = D.quad τ R + D.quad τ (P-R) +
      2 * ∑ i, (τ ((∑ j, D.c i j • R j) * (P i-R i))).re := by
  let Z := P-R
  have h₁ : (∑ i, ∑ j, D.c i j * (τ (R i * Z j)).re) =
      ∑ i, ∑ j, D.c i j * (τ (R j * Z i)).re := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]
  have h₂ : (∑ i, ∑ j, D.c i j * (τ (Z i * R j)).re) =
      ∑ i, ∑ j, D.c i j * (τ (R j * Z i)).re :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [cyc]
  have hP : D.quad τ P = D.quad τ (fun i => R i + Z i) := by
    simp [Z]
  rw [hP]
  change _ = D.quad τ R + D.quad τ Z + 2 * ∑ i, (τ ((∑ j, D.c i j • R j) * Z i)).re
  simp only [quad,mul_add,add_mul,map_add,Complex.add_re,Finset.sum_add_distrib,
    Finset.sum_mul,smul_mul_assoc,map_sum,Complex.re_sum,real_smul]
  rw [h₁,h₂]
  ring

lemma expansion (cyc : ∀ x y, τ (x*y) = τ (y*x))
    (hs : ∀ i j, D.c i j = D.c j i) (P R : Fin 4 → B)
    (hp : Projections P) (hr : Projections R) :
    D.energy τ P - D.energy τ R =
      two τ ((∑ i, P i) - ∑ i, R i) ^ 2 / 2 +
      (∑ i, (τ (D.grad R i * (P i-R i))).re) + D.quad τ (P-R) / 2 + D.tail τ P R := by
  let X := (∑ i, P i) - ∑ i, R i
  have hx : IsSelfAdjoint X := (sum_sa hp).sub (sum_sa hr)
  have he : two τ X^2 = (τ (X*X)).re := by
    have h := SmoothTrace.gnssq τ X
    rw [hx.star_eq] at h
    exact h
  have ha : D.residual P = D.residual R + X := by
    unfold residual X
    abel
  have hb (Y : B) : (∑ i, (τ (Y * (P i-R i))).re) = (τ (Y*X)).re := by
    rw [← Complex.re_sum,← map_sum,← Finset.mul_sum,Finset.sum_sub_distrib]
  change _ = two τ X ^ 2 / 2 + _ + _ + _
  rw [energy,energy,ha,he,quad_expand τ D cyc hs P R]
  simp only [grad,tail,add_mul,mul_add,map_add,Complex.add_re,map_sub,Complex.sub_re,
    Finset.sum_add_distrib,smul_mul_assoc,one_mul,real_smul,hb]
  rw [cyc X (D.residual R)]
  unfold X
  simp only [mul_sub,Finset.sum_sub_distrib]
  ring

end Data

end SynchronousBinary.Tsirelson.GlobalCritical
