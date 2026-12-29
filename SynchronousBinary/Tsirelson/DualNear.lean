import SynchronousBinary.Tsirelson.DualReflection
import SynchronousBinary.Tsirelson.ContrastPhysical
import SynchronousBinary.Tsirelson.RigidStability

/-! §16.3. Stability in an arbitrary orthonormal physical basis.
Conjugating the matrix units changes coordinates without changing the
operator represented by a physical matrix. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open Response Filter

open Rigid

variable {B : Type*} [CStarAlgebra B] (E : Ix → Ix → B)
  (he : MatrixUnits (n := 2) E)

abbrev liftMat := amplify (n := 2) E

include he

theorem lift_one : liftMat E 1 = 1 := by
  simpa [liftMat, amplify, Matrix.one_apply, ite_smul] using he.sum

theorem lift_star (A : Physical ℝ) : star (liftMat E A) = liftMat E A.transpose := by
  simp only [liftMat,amplify,Matrix.transpose_apply,star_sum,star_smul,star_trivial,he.adj]
  exact Finset.sum_comm

theorem lift_mul (A B' : Physical ℝ) :
    liftMat E (A*B') = liftMat E A * liftMat E B' := by
  have step (i k : Ix) :
      (A i k • E i k) * liftMat E B' = ∑ j, (A i k * B' k j) • E i j := by
    simp only [liftMat,amplify,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,he.mul,
      smul_ite,smul_zero,smul_smul]
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  change _ = (∑ i, ∑ k, A i k • E i k) * liftMat E B'
  simp only [Finset.sum_mul,step]
  unfold liftMat amplify
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply,Finset.sum_smul]
  exact Finset.sum_comm

def rotate (U : Physical ℝ) (i j : Ix) := liftMat E U * E i j * star (liftMat E U)

theorem rotate_units (U : Physical ℝ) (hU : U.transpose * U = 1) :
    MatrixUnits (n := 2) (rotate E U) := by
  have h₁ : star (liftMat E U) * liftMat E U = 1 := by
    rw [lift_star E he, ← lift_mul E he,hU,lift_one E he]
  have h₂ : liftMat E U * star (liftMat E U) = 1 := by
    rw [lift_star E he, ← lift_mul E he,mul_eq_one_comm.mp hU,lift_one E he]
  constructor
  · intro i j k l
    unfold rotate
    rw [← mul_assoc, ← mul_assoc, mul_assoc (_ * E i j),h₁,mul_one,
      mul_assoc (liftMat E U) (E i j),he.mul]
    split <;> simp
  · intro i j
    rw [rotate,star_mul,star_star,star_mul,he.adj,rotate,mul_assoc]
  · unfold rotate
    rw [← Finset.sum_mul,← Finset.mul_sum,he.sum,mul_one,h₂]

theorem rotate_amplify (U : Physical ℝ) (hU : U.transpose * U = 1) (A : Physical ℝ) :
    liftMat (rotate E U) (U.transpose * A * U) = liftMat E A := by
  have aux (M : Physical ℝ) :
      liftMat (rotate E U) M = liftMat E U * liftMat E M * star (liftMat E U) := by
    simp only [liftMat,rotate,amplify,Finset.sum_mul,Finset.mul_sum,mul_smul_comm,
      smul_mul_assoc]
  rw [aux,lift_star E he,← lift_mul E he,← lift_mul E he,← mul_assoc U,
    ← mul_assoc U, mul_eq_one_comm.mp hU,one_mul,mul_assoc,mul_eq_one_comm.mp hU,mul_one]

omit he in
theorem near_units (U : Matrix (Fin 5) (Fin 5) ℝ) (hU : U.transpose * U = 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {B : Type} [CStarAlgebra B] (S : Fin 4 → B), Symmetries S →
      ‖(∑ i, S i) - (4/5:ℝ) • (1:B)‖ < ε →
      ∃ E : Ix → Ix → B, Rigid.MatrixUnits (n := 2) E ∧
        ∀ i, ‖S i - Rigid.amplify (n := 2) E (U.transpose * Band.sPhys 2 i * U)‖ < δ := by
  obtain ⟨ε,hε,h⟩ := Rigid.equal_stability.{0} 2 δ hδ
  refine ⟨ε,hε,?_⟩
  intro B _ S hs hb
  obtain hB|hB := subsingleton_or_nontrivial B
  · refine ⟨fun _ _ => 0,⟨fun _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ => Subsingleton.elim _ _,Subsingleton.elim _ _⟩,fun i => ?_⟩
    rwa [Subsingleton.elim (S i - _) (0:B), norm_zero]
  have hd : ‖Defect (caseII 2) (S 0) (S 1) (S 2) (S 3)‖ < ε := by
    norm_num [Defect,caseII,size,Fin.sum_univ_succ,add_assoc] at hb ⊢
    exact hb
  obtain ⟨E,he,h₀,h₁,h₂,h₃⟩ := h B _ _ _ _ (hs 0).1 (hs 1).1 (hs 2).1 (hs 3).1
    (hs 0).2 (hs 1).2 (hs 2).2 (hs 3).2 hd
  refine ⟨rotate E U,rotate_units E he U hU,fun i => ?_⟩
  rw [show amplify (n := 2) (rotate E U) (U.transpose * Band.sPhys 2 i * U) = _
    from rotate_amplify E he U hU (Band.sPhys 2 i)]
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

end SynchronousBinary.Tsirelson.Dual.Clusters
