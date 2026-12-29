import SynchronousBinary.Tsirelson.RigidLiftPolar

/-! A unital system of matrix units in the norm reduced product lifts to
unital systems on every sufficiently late coordinate. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open Filter
open scoped Topology CStarAlgebra

variable {B : Type*} [CStarAlgebra B] {n : ℕ}

lemma MatrixUnits.proj {E : Site n → Site n → B} (h : MatrixUnits E) (i : Site n) :
    IsStarProjection (E i i) :=
  ⟨by change E i i * E i i = _; rw [h.mul,if_pos rfl],h.adj _ _⟩

lemma MatrixUnits.ortho {E : Site n → Site n → B} (h : MatrixUnits E) (i j : Site n)
    (hij : i ≠ j) : E i i * E j j = 0 := by rw [h.mul,if_neg hij]

lemma MatrixUnits.norm_le {E : Site n → Site n → B} (h : MatrixUnits E) (i j : Site n) :
    ‖E i j‖ ≤ 1 := by
  have he : ‖E i j‖ * ‖E i j‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self,h.adj,h.mul,if_pos rfl]
    exact (h.proj j).norm_le _
  nlinarith

namespace Reduction
variable {ι : Type*} [Fintype ι]

lemma OrthogonalOn.sum_univ {P : ι → B} (h : OrthogonalOn Finset.univ P) :
    IsStarProjection (∑ i, P i) := by
  constructor
  · change (∑ i, P i) * (∑ i, P i) = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have he := h.left i hi
    rw [mul_sub,mul_one,sub_eq_zero] at he
    exact he.symm
  · unfold IsSelfAdjoint
    rw [star_sum]
    exact Finset.sum_congr rfl (fun i hi => (h.1 i hi).isSelfAdjoint.star_eq)

variable (A : ℕ → Type*) [∀ i, CStarAlgebra (A i)] [∀ i, Nontrivial (A i)]

theorem lift_partition (E : ι → Q A) (hp : ∀ i, IsStarProjection (E i))
    (ho : ∀ i j, i ≠ j → E i * E j = 0) (he : ∑ i, E i = 1) :
    ∃ P : ι → ProdAlg A, (∀ j, π A (P j) = E j) ∧
      ∀ᶠ k in atTop, OrthogonalOn Finset.univ (fun i => ev A k (P i)) ∧
        ∑ i, ev A k (P i) = 1 := by
  obtain ⟨P,hP,hq⟩ := lift_finite A E hp ho Finset.univ
  have h (i : ι) : π A (P i) = E i := hP i (Finset.mem_univ _)
  have hz : π A (1-∑ i, P i) = 0 := by
    simp only [map_sub,map_one,map_sum,h,he,sub_self]
  refine ⟨P,h,?_⟩
  filter_upwards [hq,ev_null A hz] with k hk ht
  rw [map_sub,map_one,map_sum] at ht
  exact ⟨hk,(sub_eq_zero.mp (contraction_fixed_zero
    hk.sum_univ.one_sub.isIdempotentElem.eq ht)).symm⟩

lemma units_of_cols (P J : Site n → B)
    (h : OrthogonalOn Finset.univ P) (hs : ∑ i, P i = 1)
    (hr : ∀ i, star (J i) * J i = P 0 ∧ J i * P 0 = J i ∧
      P i * J i = J i ∧ J i * star (J i) = P i) :
    MatrixUnits (fun i j => J i * star (J j)) := by
  have hgram (i j : Site n) : star (J i) * J j = if i = j then P 0 else 0 := by
    by_cases e : i = j
    · rw [e,if_pos rfl,(hr j).1]
    rw [if_neg e,← (hr i).2.2.1,← (hr j).2.2.1,star_mul,
      (h.1 i (Finset.mem_univ _)).isSelfAdjoint.star_eq,mul_assoc,← mul_assoc (P i),
      h.2 i (Finset.mem_univ _) j (Finset.mem_univ _) e,zero_mul,mul_zero]
  refine ⟨?_,?_,?_⟩
  · intro i j k l
    rw [← mul_assoc,mul_assoc (J i),hgram]
    split
    · rw [(hr i).2.1]
    · rw [mul_zero,zero_mul]
  · intro i j
    rw [star_mul,star_star]
  · simpa only [fun i => (hr i).2.2.2] using hs

theorem lift_units (E : Site n → Site n → Q A) (he : MatrixUnits E) :
    ∃ L : Site n → Site n → ProdAlg A, (∀ i j, π A (L i j) = E i j) ∧
      ∀ᶠ k in atTop, MatrixUnits (fun i j => ev A k (L i j)) := by
  obtain ⟨P,hP,hh⟩ := lift_partition A (fun i => E i i) he.proj he.ortho he.sum
  have hp (i : Site n) : ∀ᶠ k in atTop, IsStarProjection (ev A k (P i)) :=
    hh.mono (fun _ h => h.1.1 i (Finset.mem_univ _))
  choose J hJ hcols using fun i => lift_partial A (P 0) (P i) (hp _) (hp _) (E i 0)
    (by rw [he.adj,he.mul,if_pos rfl,hP]) (by rw [he.adj,he.mul,if_pos rfl,hP])
    (by rw [hP,he.mul,if_pos rfl]) (by rw [hP,he.mul,if_pos rfl])
  refine ⟨fun i j => J i * star (J j),?_,?_⟩
  · intro i j
    rw [map_mul,map_star,hJ,hJ,he.adj,he.mul,if_pos rfl]
  · filter_upwards [hh,eventually_all.mpr hcols] with k hk hc
    simp only [map_mul,map_star]
    exact units_of_cols (fun i => ev A k (P i)) (fun i => ev A k (J i)) hk.1 hk.2 hc

end Reduction

lemma map_real {C : Type*} [CStarAlgebra C] (φ : B →⋆ₐ[ℂ] C) (r : ℝ) (x : B) :
    φ (r • x) = r • φ x :=
  φ.toAlgHom.toLinearMap.map_smul_of_tower r x

lemma map_amplify {C : Type*} [CStarAlgebra C] (φ : B →⋆ₐ[ℂ] C)
    (E : Site n → Site n → B) (M : Mat n) :
    φ (amplify E M) = amplify (fun i j => φ (E i j)) M := by
  simp only [amplify,map_sum,map_real]

end SynchronousBinary.Tsirelson.Rigid
