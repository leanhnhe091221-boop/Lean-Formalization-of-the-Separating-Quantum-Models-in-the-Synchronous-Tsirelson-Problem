import SynchronousBinary.Tsirelson.RigidTraceLift

/-! Common conjugacy of the two systems of matrix units. The common
conjugating element in the quotient is lifted by polar completion. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
open scoped ComplexOrder
open Reduction
universe u
variable {n : ℕ}

section Algebra
variable {B : Type*} [Ring B] [StarRing B] {E F : Site n → Site n → B}

def joinColumns (E F : Site n → Site n → B) (u : B) := ∑ i, E i 0 * u * F 0 i

lemma join_star (he : MatrixUnits E) (hf : MatrixUnits F) (u : B) :
    star (joinColumns E F u) = joinColumns F E (star u) := by
  simp only [joinColumns,star_sum,star_mul,he.adj,hf.adj,mul_assoc]

lemma join_mul (hf : MatrixUnits F) (u : B) (i j : Site n) :
    joinColumns E F u * F i j = E i 0 * u * F 0 j := by
  rw [joinColumns,Finset.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [mul_assoc _ (F 0 i),hf.mul,if_pos rfl]
  · intro l _ hne
    rw [mul_assoc _ (F 0 l),hf.mul,if_neg hne,mul_zero]

theorem join_conjugate (he : MatrixUnits E) (hf : MatrixUnits F) {u : B}
    (hu : u * F 0 0 * star u = E 0 0) (i j : Site n) :
    joinColumns E F u * F i j * star (joinColumns E F u) = E i j := by
  let Z := joinColumns E F u
  have hh : F 0 j * star Z = F 0 0 * star u * E 0 j := by
    have h := congrArg star (join_mul (E := E) hf u j 0)
    simpa only [Z,star_mul,hf.adj,he.adj,mul_assoc] using h
  change Z * F i j * star Z = _
  have hZ : Z * F i j = E i 0 * u * F 0 j := join_mul hf _ _ _
  rw [hZ,mul_assoc _ (F 0 j),hh,← mul_assoc,← mul_assoc,mul_assoc (E i 0) u,
    mul_assoc (E i 0) (u * F 0 0),hu,he.mul,if_pos rfl,he.mul,if_pos rfl]

lemma join_unit (he : MatrixUnits E) (hf : MatrixUnits F) {u : B}
    (hu : u * F 0 0 * star u = E 0 0) :
    joinColumns E F u * star (joinColumns E F u) = 1 := by
  let Z := joinColumns E F u
  calc
    _ = Z * (∑ i, F i i) * star Z := by rw [hf.sum,mul_one]
    _ = ∑ i, E i i := by
      rw [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => join_conjugate he hf hu i i
    _ = 1 := he.sum

lemma join_initial (he : MatrixUnits E) (hf : MatrixUnits F) {u : B}
    (hu : u * F 0 0 * star u = E 0 0) (hi : star u*u = 1) :
    star (joinColumns E F u) * joinColumns E F u = 1 := by
  have h : star u * E 0 0 * star (star u) = F 0 0 := by
    rw [← hu,star_star,← mul_assoc,← mul_assoc,hi,one_mul,mul_assoc,hi,mul_one]
  have hh := join_unit hf he h
  rwa [← join_star he hf,star_star] at hh

variable [Algebra ℝ B]

lemma amplify_conjugate {v : B} (h : ∀ i j, v * F i j * star v = E i j) (M : Mat n) :
    v * amplify F M * star v = amplify E M := by
  simp only [amplify,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,h]

end Algebra

namespace Trial
variable (c : ℕ → Trial.{u})

lemma q_units (F : Site n → Site n → Sections c)
    (hf : ∀ k, Rigid.MatrixUnits (fun i j => F i j k)) :
    MatrixUnits (fun i j => q c (F i j)) := by
  refine ⟨?_,?_,?_⟩
  · intro i j k l
    have he : F i j * F k l = if j=k then F i l else 0 := by
      apply Subtype.ext; funext m
      have h := (hf m).mul i j k l
      split <;> split at h <;> first | exact h | contradiction
    rw [← map_mul,he]
    split <;> simp
  · intro i j
    have he : star (F i j) = F j i := Subtype.ext (funext fun k => (hf k).adj i j)
    rw [← map_star,he]
  · have he : ∑ i, F i i = 1 := by
      apply Subtype.ext; funext m
      change atCoord c m (∑ i, F i i) = (1 : (c m).A)
      rw [map_sum]
      exact (hf m).sum
    rw [← map_sum,he,map_one]

lemma q_conjugacy (E : Site n → Site n → Target c) (he : MatrixUnits E)
    (F : Site n → Site n → Sections c)
    (hf : ∀ k, Rigid.MatrixUnits (fun i j => F i j k)) :
    ∃ u : Sections c, (∀ k, star (u k)*u k=1 ∧ u k*star (u k)=1) ∧
      ∀ i j, q c u * q c (F i j) * star (q c u) = E i j := by
  obtain ⟨U,hi,_,hu⟩ := q_match_zero c E he F hf
  have hF := q_units c F hf
  obtain ⟨u,heq,h⟩ := q_unitary c (join_initial he hF hu hi)
  refine ⟨u,h,fun i j => ?_⟩
  rw [heq]
  exact join_conjugate he hF hu i j

lemma q_block (F : Site n → Site n → Sections c) (M : Mat n) :
    q c (Rigid.amplify F M) = amplify (fun i j => q c (F i j)) M := by
  simp only [Rigid.amplify,amplify,map_sum,map_smul]

lemma amp_error (E : Site n → Site n → Target c) (F : Site n → Site n → Sections c)
    (u : Sections c) (h : ∀ i j, q c u * q c (F i j) * star (q c u) = E i j)
    {X : Sections c} {M : Mat n} (he : q c X = amplify E M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k,
      ‖(c k).τ.toPreGNS (X k-u k*Rigid.amplify (fun i j => F i j k) M*star (u k))‖ ≤
        K * (c k).η := by
  have eq : q c X = q c (u*Rigid.amplify F M*star u) := by
    rw [map_mul,map_mul,map_star,q_block,amplify_conjugate h,he]
  obtain ⟨K,hK,hk⟩ := (q_eq c _ _).mp eq
  refine ⟨K,hK,fun k => ?_⟩
  have h' := hk k
  change ‖(c k).τ.toPreGNS (X k-atCoord c k (u*Rigid.amplify F M*star u))‖ ≤ _ at h'
  rw [map_mul,map_mul,map_star,map_amplify] at h'
  exact h'

end Trial
end SynchronousBinary.Tsirelson.Rigid.LinearRepair
