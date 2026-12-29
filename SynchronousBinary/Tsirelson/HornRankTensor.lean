import SynchronousBinary.Tsirelson.HornRankKernel

/-! Elementary tensors of scalar projections with spectral atoms.
Each flag uses a separate group of column coordinates. Within one
group its atoms are mutually orthogonal in the traced algebra. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open Matrix
open scoped ComplexOrder

namespace FlagRank
variable {B : Type} [CStarAlgebra B] {R I J : Type}

def lift (X : Matrix R I ℂ) (b : B) : Matrix R I B :=
  Matrix.of fun i j => X i j • b

lemma lift_zero (b : B) : lift (0 : Matrix R I ℂ) b = 0 := by
  ext i j
  simp [lift]

lemma lift_zero' (X : Matrix R I ℂ) : lift X (0 : B) = 0 := by
  ext i j
  simp [lift]

lemma lift_mul [Fintype I] (X : Matrix R I ℂ) (Y : Matrix I J ℂ) (b c : B) :
    lift X b * lift Y c = lift (X*Y) (b*c) := by
  ext i j
  simp only [lift,mul_apply,of_apply,smul_mul_assoc,mul_smul_comm,smul_smul,
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm (Y k j)]

lemma lift_star (X : Matrix I I ℂ) (b : B) :
    star (lift X b) = lift (star X) (star b) := by
  ext i j
  simp only [lift,star_eq_conjTranspose,conjTranspose_apply,of_apply,star_smul]

lemma lift_proj [Fintype I] {X : Matrix I I ℂ} {b : B}
    (hx : IsStarProjection X) (hb : IsStarProjection b) :
    IsStarProjection (lift X b) := by
  constructor
  · change lift X b * lift X b = _
    rw [lift_mul,hx.isIdempotentElem.eq,hb.isIdempotentElem.eq]
  · change star (lift X b) = _
    rw [lift_star,hx.isSelfAdjoint.star_eq,hb.isSelfAdjoint.star_eq]

lemma lift_diag [Fintype I] [DecidableEq I] (U : Matrix R I ℂ) (E : I → B) :
    lift U (1:B) * diagonal E = Matrix.of fun i j => U i j • E j := by
  ext i j
  rw [mul_diagonal]
  exact (smul_mul_assoc (U i j) (1:B) (E j)).trans (by rw [one_mul]; rfl)

lemma lift_mass [PartialOrder B] [Fintype I] (τ : B →ₚ[ℂ] ℂ) (X : Matrix I I ℂ)
    (b : B) {d : ℕ} (h : X.trace = (d:ℂ)) : mass τ (lift X b) = (τ b).re * d := by
  simp only [mass,lift,of_apply,map_smul,smul_eq_mul,←Complex.re_sum,
    ←Finset.sum_mul]
  change (X.trace * τ b).re = _
  rw [h,mul_comm]
  simp

lemma sum_proj [Fintype I] [Fintype J] (P : J → Matrix I I B)
    (hp : ∀ j, IsStarProjection (P j))
    (ho : ∀ j k, j ≠ k → P j * P k = 0) :
    IsStarProjection (∑ j, P j) := by
  constructor
  · change (∑ j, P j) * (∑ j, P j) = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),
      (hp j).isIdempotentElem.eq]
    exact fun i _ hi => ho j i hi.symm
  · change star (∑ j, P j) = _
    simp only [star_sum,fun i => (hp i).isSelfAdjoint.star_eq]

lemma sum_mass [PartialOrder B] [Fintype I] [Fintype J] (τ : B →ₚ[ℂ] ℂ)
    (P : J → Matrix I I B) : mass τ (∑ j, P j) = ∑ j, mass τ (P j) := by
  simp only [mass,Matrix.sum_apply,map_sum,Complex.re_sum]
  rw [Finset.sum_comm]

end FlagRank

end SynchronousBinary.Tsirelson.Weighted.Horn
