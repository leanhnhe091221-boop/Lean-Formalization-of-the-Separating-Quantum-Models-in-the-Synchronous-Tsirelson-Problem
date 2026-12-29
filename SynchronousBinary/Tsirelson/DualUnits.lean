import SynchronousBinary.Tsirelson.DualOrdered
import SynchronousBinary.Tsirelson.RigidLiftUnits
import SynchronousBinary.Tsirelson.SymmetryLaw

/-! §16.3. Physical coordinates inside the competing matrix algebra.
Replicating a corner along the five diagonal units makes its trace the
normalized corner trace. No dimension divisibility assumption is used. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open Response Filter

open MatrixAnalysis AppendixB
variable {V : Type*} [CStarAlgebra V] (E : Ix → Ix → V)

def units (X : V) : Physical V :=
  Matrix.of fun i j => ∑ a, E a i * X * E j a

theorem units_apply (X : V) (i j : Ix) :
    units E X i j = ∑ a, E a i * X * E j a := rfl

variable (hE : Rigid.MatrixUnits (n := 2) E)
include hE

theorem units_one : units E 1 = 1 := by
  ext i j
  rw [units_apply,Matrix.one_apply]
  simp only [mul_one,hE.mul]
  split <;> simp_all only [hE.sum, Finset.sum_const_zero]

theorem units_mul (X Y : V) : units E (X*Y) = units E X * units E Y := by
  ext i j
  have hm (a b k : Ix) :
      E a i * X * E k a * (E b k * Y * E j b) =
        if a = b then E b i * X * E k k * Y * E j b else 0 := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (E a i * X), hE.mul]
    by_cases h : b = a
    · subst b
      simp
    · simp [Ne.symm h]
  rw [Matrix.mul_apply]
  simp only [units_apply,Finset.sum_mul,Finset.mul_sum,hm,Finset.sum_ite_eq',Finset.mem_univ,
    ↓reduceIte]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hE.sum, mul_one]
  simp only [mul_assoc]

theorem units_pow (X : V) (k : ℕ) : units E (X^k) = units E X ^ k := by
  induction k with
  | zero => simp [units_one E hE]
  | succ k ih => rw [pow_succ,pow_succ,units_mul E hE,ih]

theorem units_sa {X : V} (hx : IsSelfAdjoint X) : IsSelfAdjoint (units E X) := by
  unfold IsSelfAdjoint
  ext i j
  rw [Matrix.star_apply]
  simp only [units_apply,star_sum,star_mul,hE.adj,hx.star_eq,mul_assoc]

theorem units_norm (X : V) (i j : Ix) : ‖units E X i j‖ ≤ 5 * ‖X‖ := by
  rw [units_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Ix, ‖X‖ := Finset.sum_le_sum (fun a _ => by
      apply (norm_mul_le _ _).trans
      apply (mul_le_of_le_one_right (norm_nonneg _) (hE.norm_le _ _)).trans
      apply (norm_mul_le _ _).trans
      exact mul_le_of_le_one_left (norm_nonneg _) (hE.norm_le _ _))
    _ = _ := by simp [Ix]

theorem units_trace [PartialOrder V] (θ : V →ₚ[ℂ] ℂ)
    (cyc : ∀ x y, θ (x*y) = θ (y*x)) (X : V) (k : ℕ) :
    law θ (units E X) k = 5 * (θ (X^k)).re := by
  have aux (i a : Ix) :
      θ (E a i * X ^ k * E i a) = θ (E i i * X ^ k) := by
    rw [cyc, ← mul_assoc, hE.mul, if_pos rfl]
  rw [law,← units_pow E hE]
  simp only [units_apply,map_sum,Complex.re_sum,aux]
  rw [Finset.sum_comm]
  have hs : (∑ i, (θ (E i i * X^k)).re) = (θ (X^k)).re := by
    rw [← Complex.re_sum,← map_sum,← Finset.sum_mul,hE.sum,one_mul]
  simp only [hs]
  simp [Ix]

omit hE in
theorem trial_of_units [PartialOrder V] (θ : V →ₚ[ℂ] ℂ)
    (cyc : ∀ x y, θ (x*y) = θ (y*x))
    (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (f : Limit d ≃⋆ₐ[ℂ] V) (hf : ∀ x, θ (f x) = targetTrace d hd x)
    (p : Rank) (κ : Ix → ℝ) (F : EntryForm) (L : ℕ → ℝ)
    (X : V) (he : Rigid.MatrixUnits (n := 2) E)
    (hx : IsSelfAdjoint X) (hs : (∑ i, units E X i i) = 0)
    (hl : ∀ k : ℕ, 5 * (θ (X^k)).re = L k) {R : ℝ} (hb : ‖X‖ ≤ R) :
    BoundedPair p κ F L (5*R) (slope p κ θ (units E X))
      (amplified F θ.toLinearMap (units E X)) := by
  let Y := units E X
  let q := entryEquiv f.symm
  have htr (x) : targetTrace d hd (f.symm x) = θ x := by rw [← hf,f.apply_symm_apply]
  have hq (T : Physical V) (i j) : q T i j = f.symm (T i j) := rfl
  refine ⟨d,hd,q Y,(units_sa E he hx).map q,?_,?_,?_,?_,?_⟩
  · simp only [hq,← map_sum,Y,hs,map_zero]
  · intro k
    rw [law, ← map_pow]
    simp only [hq,htr]
    exact (units_trace E he θ cyc X k).trans (hl k)
  · simp only [slope,hq,htr,Y]
  · unfold curvature amplified
    simp only [hq, ← map_mul, htr,Y]
    rfl
  · intro i j
    rw [hq]
    apply (NonUnitalStarAlgHom.norm_apply_le
      ((matrixLeftRepresentation d hd (hyperfilter ℕ)).comp f.symm.toStarAlgHom) (Y i j)).trans
    exact (units_norm E he X i j).trans (mul_le_mul_of_nonneg_left hb (by norm_num))

end SynchronousBinary.Tsirelson.Dual.Clusters
