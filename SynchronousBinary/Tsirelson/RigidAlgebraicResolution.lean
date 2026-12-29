import SynchronousBinary.Tsirelson.RigidAlgebraicPath

/-! Algebraic spectral idempotents. Self-adjointness follows from the
distinct real eigenvalues and the partition of unity, even without properness
of the involution on the error quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
open Polynomial
variable {n : ℕ}

def reorder (i : Site n) : Site n :=
  if i.val % 2 = 0 then i else ⟨2*n-i.val,by omega⟩

lemma reorder_coord (i : Site n) :
    (caseII n).x i = 2 - (reorder i).val*(4/size n) := by
  have he : (↑(2*n+1:ℕ):ℝ)*(4/size n) = 4 := mul_div_cancel₀ _ (size_pos n).ne'
  rw [Nat.cast_add,Nat.cast_one] at he
  change coord (1+1) (4/size n) i = _
  unfold coord reorder
  split
  · norm_num
  · simp only [Nat.cast_sub (by omega : i.val ≤ 2*n)]
    linarith

lemma chain_poly (n : ℕ) :
    (∏ i : Site n, (X - C ((caseII n).x i))) =
      ∏ k ∈ Finset.range (2*n+1), up (4/size n) k := by
  have inj : Function.Injective (@reorder n) := by
    intro i j he
    apply (caseII n).x_injective
    rw [reorder_coord,reorder_coord,he]
  rw [← Fin.prod_univ_eq_prod_range]
  apply Fintype.prod_equiv (Equiv.ofBijective _ ⟨inj,Finite.surjective_of_injective inj⟩)
  intro i
  rw [reorder_coord]
  rfl

variable {A : Type*} [Ring A] [Algebra ℝ A]

lemma lagrange_killed {x : Site n → ℝ} (D : A)
    (h : aeval D (∏ j, (X-C (x j))) = 0) (i : Site n) :
    D * aeval D (Lagrange.basis Finset.univ x i) =
      x i • aeval D (Lagrange.basis Finset.univ x i) := by
  have he : (X-C (x i)) * Lagrange.basis Finset.univ x i =
      (∏ j ∈ Finset.univ.erase i, C (x i - x j)⁻¹) * (∏ j, (X-C (x j))) := by
    rw [Lagrange.basis]
    simp only [Lagrange.basisDivisor,Finset.prod_mul_distrib]
    rw [mul_comm,mul_assoc,Finset.prod_erase_mul _ (fun j => X-C (x j)) (Finset.mem_univ i)]
  have hz := congrArg (aeval D) he
  rw [map_mul,map_mul _ _ (∏ j, (X-C (x j))),h,mul_zero,map_sub,aeval_X,aeval_C,
    Algebra.algebraMap_eq_smul_one,sub_mul,smul_mul_assoc,one_mul,sub_eq_zero] at hz
  exact hz

variable [StarRing A] [StarModule ℝ A]

structure Partition (x : Site n → ℝ) (D : A) (P : Site n → A) : Prop where
  simple : Function.Injective x
  self : IsSelfAdjoint D
  proj : ∀ i, IsStarProjection (P i)
  sum : ∑ i, P i = 1
  eig : ∀ i, D * P i = x i • P i

lemma separate {D V W : A} {x y : ℝ} (hd : IsSelfAdjoint D)
    (hx : D*V = x • V) (hy : D*W = y • W) (hn : x ≠ y) : star V * W = 0 := by
  have he : star V * D = x • star V := by
    simpa only [star_mul,hd.star_eq,star_smul,star_trivial] using congrArg star hx
  have h : x • (star V * W) = y • (star V * W) := by
    rw [← smul_mul_assoc,← he,mul_assoc,hy,mul_smul_comm]
  apply smul_right_injective A (sub_ne_zero.mpr hn)
  simp only [sub_smul,h,sub_self,smul_zero]

lemma partition {D : A} (h : IsSelfAdjoint D) {x : Site n → ℝ} (hx : Function.Injective x)
    (he : aeval D (∏ j, (X-C (x j))) = 0) : ∃ P, Partition x D P := by
  let P (i : Site n) := aeval D (Lagrange.basis Finset.univ x i)
  have hp : ∑ i, P i = 1 := by
    dsimp only [P]
    rw [← map_sum,Lagrange.sum_basis hx.injOn Finset.univ_nonempty,map_one]
  have hd (i : Site n) : D*P i = x i • P i := lagrange_killed D he i
  refine ⟨P,hx,h,?_,hp,hd⟩
  intro i
  have hproj : star (P i) * P i = P i := by
    calc
      _ = ∑ j, star (P j) * P i := by
        symm
        apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        intro j _ hne
        exact separate h (hd j) (hd i) (hx.ne hne)
      _ = P i := by rw [← Finset.sum_mul,← star_sum,hp,star_one,one_mul]
  have hs : IsSelfAdjoint (P i) := hproj ▸ IsSelfAdjoint.star_mul_self (P i)
  exact ⟨by change P i * P i = _; rwa [hs.star_eq] at hproj,hs⟩

namespace Partition
variable {x : Site n → ℝ} {D : A} {P : Site n → A} (r : Partition x D P)
include r

lemma annihilate {V : A} {a : ℝ} (he : D * V = a • V) (i : Site n)
    (hn : x i ≠ a) : P i * V = 0 := by
  simpa only [(r.proj i).isSelfAdjoint.star_eq] using separate r.self (r.eig i) he hn

lemma ortho {i j : Site n} (hne : i ≠ j) : P i * P j = 0 :=
  r.annihilate (r.eig j) i (r.simple.ne hne)

lemma support {V : A} {i : Site n} (he : D * V = x i • V) : P i * V = V := by
  calc
    _ = ∑ j, P j * V := by
      symm
      apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      intro j _ hne
      exact r.annihilate he j (r.simple.ne hne)
    _ = V := by rw [← Finset.sum_mul,r.sum,one_mul]

lemma complement (b : ℝ) : Partition (fun i => b-x i) (b • (1 : A) - D) P := by
  refine ⟨fun _ _ he => r.simple (sub_right_injective he),?_,r.proj,r.sum,?_⟩
  · simp only [IsSelfAdjoint,star_sub,star_smul,star_trivial,star_one,r.self.star_eq]
  · intro i
    rw [sub_mul,smul_mul_assoc,one_mul,r.eig,sub_smul]

end Partition
end SynchronousBinary.Tsirelson.Rigid.LinearRepair
