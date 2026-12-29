import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Combinatorics.Nullstellensatz

/-! Appendix A.2, excluding small denominators for the unused sum.
An interpolation argument using ordered disjoint grids replaces the
pole-divisor discussion. The bound on the number of sites is harmless
in the assertion for all sufficiently large dimensions. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open MvPolynomial Finset
set_option maxHeartbeats 1300000

variable {ι L : Type*} [Fintype ι] [Field L]

def reciprocal (e : ι → L) (f : Option (Fin 8) → ι) (j : Fin 8) :=
  (e (f (some j)) - e (f none))⁻¹

def totalGap (e : ι → L) (o : ι) := ∑ i, (e i - e o)

def unusedSum (e : ι → L) (f : Option (Fin 8) → ι) :=
  totalGap e (f none) - ∑ i, (e (f (some i)) - e (f none))

def sumPolynomial (z : L) : MvPolynomial (Fin 8) L :=
  C z * ∏ i, X i - ∑ i, ∏ j ∈ univ.erase i, X j

theorem sumPolynomial_degree (z : L) : (sumPolynomial z).totalDegree ≤ 8 := by
  unfold sumPolynomial
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_finsetProd _ _).trans (by simp)
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_finsetProd _ _).trans
  simp

theorem sumPolynomial_eval (e : ι → L) (he : Function.Injective e)
    (f : Option (Fin 8) → ι) (hf : Function.Injective f) :
    eval (reciprocal e f) (sumPolynomial (totalGap e (f none))) =
      (∏ i, reciprocal e f i) * unusedSum e f := by
  simp only [sumPolynomial,map_sub,map_mul,map_prod,map_sum,eval_X,eval_C,unusedSum]
  rw [mul_sub,Finset.mul_sum,mul_comm (totalGap _ _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : e (f (some i)) - e (f none) ≠ 0 :=
    sub_ne_zero.mpr (he.ne (hf.ne (Option.some_ne_none i)))
  rw [← mul_prod_erase univ (reciprocal e f) (mem_univ i),mul_comm (reciprocal e f i),
    mul_assoc]
  unfold reciprocal
  rw [inv_mul_cancel₀ hi,mul_one]

theorem grid_zero (e : ι → L) (he : Function.Injective e) (hn : 81 ≤ Fintype.card ι)
    (o : ι) (P : MvPolynomial (Fin 8) L) (hp : P.totalDegree ≤ 9)
    (h : ∀ f : Option (Fin 8) → ι, Function.Injective f → f none = o →
      eval (reciprocal e f) P = 0) : P = 0 := by
  classical
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option (Fin 8 × Fin 10)) ≤ Fintype.card ι by simpa using hn)
  let u := g.trans (Equiv.swap (g none) o).toEmbedding
  have hu : u none = o := by simp [u]
  let t := fun i j => (e (u (some (i,j))) - e o)⁻¹
  let S := fun i => univ.image (t i)
  apply eq_zero_of_eval_zero_at_prod_finset P S
  · intro i
    have ht : Function.Injective (t i) := by
      intro j k hj
      have he' := he (sub_left_inj.mp (inv_injective hj))
      exact congrArg Prod.snd (Option.some.inj (u.injective he'))
    apply (degreeOf_le_totalDegree P i).trans_lt
    unfold S
    rw [card_image_of_injective _ ht,card_univ,Fintype.card_fin]
    omega
  intro x hx
  choose j _ hj using fun i => mem_image.mp (hx i)
  let f := fun y => u (Option.map (fun i => (i,j i)) y)
  have hf : Function.Injective f := by
    rintro (_|i) (_|k) h'
    all_goals have := u.injective h'
    all_goals simp at this ⊢
    exact this.1
  have hr : x = reciprocal e f := by
    funext i
    rw [← hj]
    change _ = (e (u (some (i,j i))) - e (u none))⁻¹
    rw [hu]
  rw [hr]
  exact h f hf hu

end SynchronousBinary.Tsirelson.Permute

namespace SynchronousBinary.Tsirelson.Permute
open MvPolynomial Finset
variable {ι L : Type*} [Fintype ι] [Field L]

theorem totalGap_injective [CharZero L] (e : ι → L) (he : Function.Injective e) :
    Function.Injective (totalGap e) := by
  intro i j hij
  have hn : (Fintype.card ι : L) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  simp only [totalGap,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hij
  exact he (mul_left_cancel₀ hn (sub_right_inj.mp hij))

theorem no_low_identity [CharZero L] (e : ι → L) (he : Function.Injective e)
    (hn : 81 ≤ Fintype.card ι)
    (P Q : MvPolynomial (Fin 8) L) (hp : P.totalDegree ≤ 9)
    (hq : Q.totalDegree ≤ 1) (hne : Q ≠ 0)
    (h : ∀ f : Option (Fin 8) → ι, Function.Injective f →
      eval (reciprocal e f) P =
        ((∏ i, reciprocal e f i) * unusedSum e f) * eval (reciprocal e f) Q) : False := by
  have hi (o : ι) : P = sumPolynomial (totalGap e o) * Q := by
    apply sub_eq_zero.mp
    apply grid_zero e he hn o
    · apply (totalDegree_sub _ _).trans
      exact max_le hp ((totalDegree_mul _ _).trans (Nat.add_le_add (sumPolynomial_degree _) hq))
    · intro f hf ho
      rw [map_sub,map_mul,← ho,sumPolynomial_eval e he f hf,h f hf,sub_self]
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  have ht := mul_right_cancel₀ hne ((hi i).symm.trans (hi j))
  have hx : (∏ k : Fin 8, (X k : MvPolynomial (Fin 8) L)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun k _ => X_ne_zero _
  exact hij (totalGap_injective e he (C_injective _ _ (mul_right_cancel₀ hx (sub_left_inj.mp ht))))

end SynchronousBinary.Tsirelson.Permute
