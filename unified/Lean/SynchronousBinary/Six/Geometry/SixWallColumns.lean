import SynchronousBinary.Six.Analysis.SixRectangularFolding

/-! A column for each group of measurement deletions. Multiple labels may
share a position within their own PVM; orthogonality only across the two
groups of *sites* is required. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.BlockTrace
open Finset Matrix LogTrace
open scoped ComplexOrder CStarAlgebra Classical Ring
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {X K : Type} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
variable {I : K→Type} [∀ k,Fintype (I k)]

def spike (x : X) (k : X) (a : A) : A := if k=x then a else 0
def columns (F : ∀ k,Resolution (I k) A) (atSite : ∀ k,I k→X) : Matrix X K A := fun x k=>∑ i,spike (atSite k i) x ((F k).proj i)
def delProj (F : ∀ k,Resolution (I k) A) (atSite : ∀ k,I k→X) : Matrix X X A := columns F atSite*(columns F atSite)ᴴ

def rowProduct (G : Matrix X X ℂ) (F : ∀ k,Resolution (I k) A) (atSite : ∀ k,I k→X) : Matrix K K A := fun k l=>
  ∑ i,∑ j,G (atSite k i) (atSite l j) • ((F k).proj i*(F l).proj j)

private lemma star_spike (x k : X) (a : A) : star (spike x k a)=spike x k (star a) := by simp only [spike,apply_ite star,star_zero]
private lemma overlap (u v : X) (a b : A) : (∑ x,spike u x a*spike v x b)=(if u=v then a*b else 0) := by
  rw [sum_eq_single u]
  · by_cases h : u=v <;> simp [spike,h]
  · intro x _ ne; simp [spike,ne]
  · simp

lemma columns_iso (F : ∀ k,Resolution (I k) A) (atSite : ∀ k,I k→X) (disjoint : ∀ k l,k≠l → ∀ i j,atSite k i≠atSite l j) :
    (columns F atSite)ᴴ*columns F atSite=1 := by
  apply Matrix.ext; intro k l; rw [Matrix.mul_apply,Matrix.one_apply]; simp only [Matrix.conjTranspose_apply,columns,star_sum,star_spike,(F _).selfAdjoint _ |>.star_eq,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]; conv_lhs => arg 2; intro i; rw [sum_comm]
  simp only [overlap]; by_cases eq : k=l
  · subst l; rw [if_pos rfl,←(F k).total]; apply sum_congr rfl; intro i _; rw [sum_eq_single i]; · simp [(F k).idem]
    · intro j _ ne; simp [(F k).orth _ _ ne]
    · simp
  · rw [if_neg eq]; apply sum_eq_zero; intro i _; apply sum_eq_zero; intro j _; rw [if_neg (disjoint k l eq j i)]

private lemma row_spike (u v : X) (a b : A) (G : Matrix X X ℂ) :
    (∑ x,∑ y,(spike u x a*(algebraMap ℂ A (G x y)))*spike v y b)=G u v • (a*b) := by
  rw [sum_eq_single u]
  · rw [sum_eq_single v]
    · simp [spike,Algebra.algebraMap_eq_smul_one,mul_smul_comm,smul_mul_assoc]
    · intro y _ ne; simp [spike,ne]
    · simp
  · intro x _ ne; apply sum_eq_zero; intro y _; simp [spike,ne]
  · simp

lemma folded_entries (F : ∀ k,Resolution (I k) A) (atSite : ∀ k,I k→X) (G : Matrix X X ℂ) :
    (columns F atSite)ᴴ*(G.map (algebraMap ℂ A))*columns F atSite=rowProduct G F atSite := by
  apply Matrix.ext; intro k l; simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,columns,Matrix.map_apply,star_sum,star_spike,(F _).selfAdjoint _ |>.star_eq,Finset.sum_mul,Finset.mul_sum]
  -- Move the two label sums outside the site sums; their products keep their order.
  conv_lhs => rw [sum_comm]; arg 2; intro j; rw [sum_comm]; arg 2; intro x; rw [sum_comm]
  conv_lhs => arg 2; intro j; rw [sum_comm]
  conv_lhs => rw [sum_comm]
  change _=∑ i,∑ j,G (atSite k i) (atSite l j) • ((F k).proj i*(F l).proj j)
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; exact row_spike ..

/-- Entrywise error estimate independent of the ambient C*-algebra. -/
lemma row_error (F : ∀ k,Resolution (I k) A) (atSite : ∀ k,I k→X) (G H : Matrix X X ℂ) (k l : K) :
    ‖rowProduct G F atSite k l-rowProduct H F atSite k l‖ ≤ ∑ i,∑ j,‖G (atSite k i) (atSite l j)-H (atSite k i) (atSite l j)‖ := by
  simp only [rowProduct,←Finset.sum_sub_distrib,←sub_smul]; apply (norm_sum_le _ _).trans; apply sum_le_sum; intro i _
  apply (norm_sum_le _ _).trans; apply sum_le_sum; intro j _; rw [norm_smul]
  have p := IsStarProjection.norm_le _ ((F k).isProj i); have q := IsStarProjection.norm_le _ ((F l).isProj j)
  exact mul_le_of_le_one_right (norm_nonneg _) ((norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) q).trans p))

end SynchronousBinary.Six.Path.BlockTrace
