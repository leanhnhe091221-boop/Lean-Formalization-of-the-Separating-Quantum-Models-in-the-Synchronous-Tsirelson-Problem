import SynchronousBinary.Tsirelson.RigidTraceMatrix
import SynchronousBinary.Tsirelson.RigidTraceDiffuse

/-! Lemma 7.3, with the matrix case written in terms of the repository's
dimension-normalized Hilbert–Schmidt norm and explicit Kronecker blocks. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open MatrixAnalysis

variable {n d k : ℕ}

def siteUnits (e : Site n × Fin k ≃ Fin d) (i j : Site n) : CMatrix d :=
  ∑ a, Matrix.single (e (i,a)) (e (j,a)) 1

lemma siteUnits_spec (e : Site n × Fin k ≃ Fin d) : Rigid.MatrixUnits (siteUnits e) := by
  refine ⟨?_,?_,?_⟩
  · intro i j l m
    unfold siteUnits
    rw [Finset.sum_mul]
    by_cases h : j=l
    · subst l
      rw [if_pos rfl]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum,Finset.sum_eq_single_of_mem a (Finset.mem_univ a),
        Matrix.single_mul_single_same,one_mul]
      intro b _ hn
      exact Matrix.single_mul_single_of_ne _ _ _ _ (fun h' =>
        hn (congrArg Prod.snd (e.injective h').symm)) _
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro a _
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun b _ => Matrix.single_mul_single_of_ne _ _ _ _
        (fun h' => h (congrArg Prod.fst (e.injective h'))) _
  · intro i j
    simp only [siteUnits,star_sum,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,star_one]
  · unfold siteUnits
    have h := e.sum_comp (fun j => Matrix.single j j (1:ℂ))
    rw [Fintype.sum_prod_type,Matrix.sum_single_one] at h
    exact h

theorem matrix_units (n d : ℕ) (h : 2*n+1 ∣ d) :
    ∃ F : Site n → Site n → CMatrix d, Rigid.MatrixUnits F := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨_,siteUnits_spec (n:=n) (k:=k) finProdFinEquiv⟩

def matrixDistance (F : Site n → Site n → CMatrix d) (p q r s u : CMatrix d) :=
  Real.sqrt (hsNorm (p-u*base F (caseII n).first.S*star u)^2 +
    hsNorm (q-u*base F (caseII n).first.T*star u)^2 +
    hsNorm (r-u*base F (caseII n).second.S*star u)^2 +
    hsNorm (s-u*base F (caseII n).second.T*star u)^2)

/-- Lemma 7.3, matrix case. The norm constant is independent of the multiplicity. -/
theorem matrix_stability (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 0 < d → 2*n+1 ∣ d →
      ∃ F : Site n → Site n → CMatrix d, Rigid.MatrixUnits F ∧
        ∀ p q r s : CMatrix d, IsStarProjection p → IsStarProjection q →
          IsStarProjection r → IsStarProjection s →
          ∃ u : CMatrix d, star u*u=1 ∧ u*star u=1 ∧
            matrixDistance F p q r s u ≤ C * hsNorm (p+q+r+s-(2+2/size n) • (1:CMatrix d)) := by
  obtain ⟨C,hC,h⟩ := repair_bound.{0} n
  refine ⟨C,hC,?_⟩
  intro d hd he
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨F,hF⟩ := matrix_units n d he
  refine ⟨F,hF,?_⟩
  simpa only [distance,sq,η,matrixDistance,matrixTrace_norm] using
    h _ _ (repairable_matrix d) F hF

end SynchronousBinary.Tsirelson.Rigid.LinearRepair
