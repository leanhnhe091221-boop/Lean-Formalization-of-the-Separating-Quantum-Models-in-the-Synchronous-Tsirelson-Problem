import SynchronousBinary.Tsirelson.AppendixACaseI
import SynchronousBinary.Tsirelson.PhysicalReal
import SynchronousBinary.Tsirelson.WordDiagonal
import SynchronousBinary.Tsirelson.WordShiftField

/-! Physical matrices at the actual rigid block. The abbreviations agree
definitionally with the alternating-pair matrices of Appendix A. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.Weights
open Matrix AppendixA
open scoped Matrix.Norms.L2Operator
variable {m : ℕ} (p : Weights m)

def a := p.u + p.v
def h := p.u^2 - p.v^2
def g := p.w^2 - p.z^2

def A : Mat m := p.u • p.first.S + p.v • p.first.T
def B : Mat m := p.w • p.second.S + p.z • p.second.T
abbrev H : Mat m := difference p.first
abbrev G : Mat m := difference p.second

lemma x_site (i : Site m) : p.x i = Word.site p.a p.b i.val := rfl

lemma x_ne_zero (i : Site m) : p.x i ≠ 0 := x_ne p i

lemma bx_ne_zero (had : Admissible p) (i : Site m) : p.b-p.x i ≠ 0 := by
  change p.second.x i ≠ 0
  by_cases e : i=p.second.endpt
  · rw [e,p.second.outer]; exact had.2.2.2
  exact p.second.interior_ne_zero e

lemma A_eq : p.A = diagonal p.x := p.first.sum_eq
lemma B_eq : p.B = diagonal (fun i => p.b-p.x i) := p.second.sum_eq

lemma A_site : p.A = diagonal (fun i : Site m => Word.site p.a p.b i.val) := p.A_eq

lemma H_diag (i : Site m) : p.H i i = p.h / p.x i := by
  rw [H,diff_diag _ _ (p.x_ne_zero i),h,pow_two,pow_two,div_eq_mul_inv]; rfl

lemma G_diag (had : Admissible p) (i : Site m) : p.G i i = p.g / (p.b-p.x i) := by
  rw [G,diff_diag _ _ (p.bx_ne_zero had i),g,pow_two,pow_two,div_eq_mul_inv]; rfl

lemma H_off {i j : Site m} (hij : i ≠ j) :
    p.H i j = if leftFlip i=j then 2*p.u*p.first.g i else 0 := diff_off _ hij

lemma G_off {i j : Site m} (hij : i ≠ j) :
    p.G i j = if rightFlip i=j then 2*p.w*p.second.g i else 0 := diff_off _ hij

lemma H_sq : p.H^2 = (2*(p.u^2+p.v^2)) • (1:Mat m) - p.A^2 :=
  (Word.pair_relation _ _ _ _ p.first.S_sq p.first.T_sq).2

lemma G_sq : p.G^2 = (2*(p.w^2+p.z^2)) • (1:Mat m) - p.B^2 :=
  (Word.pair_relation _ _ _ _ p.second.S_sq p.second.T_sq).2

lemma disjoint {i j : Site m} (hij : i ≠ j) : p.H i j = 0 ∨ p.G j i = 0 := by
  rw [H,G,diff_off _ hij,diff_off _ hij.symm]
  by_cases e : p.first.flip i=j
  · right
    exact if_neg (by
      intro f
      have h₁ := (first_matching p i j hij).mp e
      have h₂ := (second_matching p j i hij.symm).mp f
      omega)
  exact Or.inl (if_neg e)

lemma HG_diag (i : Site m) : (p.H*p.G) i i = p.H i i * p.G i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro j _ hj
  exact mul_eq_zero.mpr (p.disjoint hj.symm)

lemma GH_diag (i : Site m) : (p.G*p.H) i i = p.H i i * p.G i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),mul_comm]
  intro j _ hj
  exact mul_eq_zero.mpr (p.disjoint hj).symm

def field (a₂ a₁ u v z : ℝ) : Mat m :=
  a₂ • p.A^2 + a₁ • p.A + u • p.H + v • p.G + z • (p.H*p.G+p.G*p.H)

def parameters (a₂ a₁ u v z : ℝ) : Word.Shift.Parameters :=
  ⟨Physical.realW p,p.b,a₂,a₁,u,v,z⟩

lemma field_eval (a₂ a₁ u v z : ℝ) :
    (p.parameters a₂ a₁ u v z).eval (Physical.realS p) = p.field a₂ a₁ u v z := by
  rw [field,pow_two]
  rfl

lemma field_appendix (r : AppendixA.P) :
    p.field (r 3) (r 4) (r 5) (r 6) (r 7) = physicalK p r := by
  rw [field,A_eq]
  rfl

lemma field_entry (had : Admissible p) (a₂ a₁ u v z : ℝ) (i : Site m) :
    p.field a₂ a₁ u v z i i = a₂*(p.x i)^2 + a₁*p.x i +
      u*(p.h/p.x i) + v*(p.g/(p.b-p.x i)) + 2*z*(p.h/p.x i)*(p.g/(p.b-p.x i)) := by
  simp only [field,A_eq,diagonal_pow,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    diagonal_apply_eq,Pi.pow_apply,HG_diag,GH_diag,H_diag,G_diag _ had]
  ring

lemma field_diagonal :
    p.field 1 (-100) 0 0 0 = diagonal (fun i => (p.x i)^2 - 100*p.x i) := by
  ext i j
  by_cases hij : i=j <;> simp [field,A_eq,diagonal_pow,hij]
  ring

lemma field_difference (i : Site m) :
    p.field 1 (-100) 0 0 0 i i - p.field 1 (-100) 0 0 0 0 0 =
      Word.diagonalGap p.a p.b 100 i.val := by
  have h₀ : p.x 0 = p.a := by simp [x_site,Word.site]
  rw [field_diagonal,diagonal_apply_eq,diagonal_apply_eq,h₀,x_site]
  rfl

end SynchronousBinary.Tsirelson.Rigid.Weights
