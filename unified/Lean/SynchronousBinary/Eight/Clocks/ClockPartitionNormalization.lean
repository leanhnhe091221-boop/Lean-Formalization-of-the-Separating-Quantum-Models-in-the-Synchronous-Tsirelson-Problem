import SynchronousBinary.Eight.Clocks.ClockPartitionEntries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace SynchronousBinary.ClockPartition
open Matrix
open scoped ComplexOrder
variable {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq J]

lemma rho_nonneg (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ SynchronousBinary.rho x :=
  div_nonneg (sub_nonneg.mpr hx1) (by linarith)

lemma mass_pos (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (j : J) : 0 < mass p x j := by
  obtain ⟨i,hi⟩ := hp j
  have h := Finset.single_le_sum (a := i) (s := Finset.univ.filter (fun i => p i=j))
    (f := fun i => 1+SynchronousBinary.rho (x i))
    (fun k _ => by linarith [rho_nonneg (x k) (hx k) (hx1 k)]) (by simp [hi])
  exact lt_of_lt_of_le (by linarith [rho_nonneg (x i) (hx i) (hx1 i)]) h

lemma scale_sq (p : I → J) (x : I → ℝ) (j : J) (hj : 0 ≤ mass p x j) :
    scale p x j^2=(mass p x j)⁻¹ := by
  rw [scale,inv_pow,Real.sq_sqrt hj]

lemma coefficient_fiber_sum (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) (j : J) :
    (∑ r : I ⊕ I, if Sum.elim p p r=j then coefficient p x r^2 else 0)=1 := by
  rw [Fintype.sum_sum_type]
  simp only [coefficient,Sum.elim_inl,Sum.elim_inr]
  rw [← Finset.sum_add_distrib]
  have he (i : I) :
      (if p i=j then scale p x (p i)^2 else 0)+
      (if p i=j then (-Real.sqrt (SynchronousBinary.rho (x i))*scale p x (p i))^2 else 0)=
      (if p i=j then 1+SynchronousBinary.rho (x i) else 0)*scale p x j^2 := by
    split_ifs with hi
    · rw [hi,mul_pow,neg_sq,Real.sq_sqrt (rho_nonneg _ (hx i) (hx1 i))]
      ring
    · simp
  simp_rw [he]
  rw [← Finset.sum_mul,← Finset.sum_filter]
  change mass p x j*scale p x j^2=1
  rw [scale_sq p x j (mass_pos p hp x hx hx1 j).le,
    mul_inv_cancel₀ (mass_pos p hp x hx hx1 j).ne']

variable [CStarAlgebra A]

lemma columns_isometry (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1) :
    (columns p x : Matrix (I ⊕ I) J A)ᴴ*columns (A := A) p x=1 := by
  ext j l
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,columns]
  by_cases h : j=l
  · subst l
    simp only [Matrix.one_apply_eq]
    have he (r : I ⊕ I) :
        star (if Sum.elim p p r=j then (coefficient p x r:ℂ) • (1:A) else 0)*
        (if Sum.elim p p r=j then (coefficient p x r:ℂ) • (1:A) else 0)=
        (((if Sum.elim p p r=j then coefficient p x r^2 else 0):ℝ):ℂ) • (1:A) := by
      split_ifs <;> simp [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,pow_two,← Complex.ofReal_mul,Complex.coe_smul]
    simp_rw [he]
    rw [← Finset.sum_smul,← Complex.ofReal_sum,coefficient_fiber_sum p hp x hx hx1 j]
    simp
  · rw [Matrix.one_apply_ne h]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : Sum.elim p p r=j
    · have hr' : Sum.elim p p r≠l := fun hl => h (hr.symm.trans hl)
      simp [hr,hr',h]
    · simp [hr]

lemma compression_isProjection (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (g : Matrix J J A) (hg : IsStarProjection g) : IsStarProjection (compression p x g) := by
  have hV := columns_isometry (A := A) p hp x hx hx1
  constructor
  · change (columns p x*g*(columns p x)ᴴ)*(columns p x*g*(columns p x)ᴴ)=_
    calc
      _ = columns p x*(g*((columns p x)ᴴ*columns p x)*g)*(columns p x)ᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV,Matrix.mul_one,hg.isIdempotentElem.eq]; rfl
  · change (columns p x*g*(columns p x)ᴴ)ᴴ=columns p x*g*(columns p x)ᴴ
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      show gᴴ=g from hg.isSelfAdjoint,Matrix.mul_assoc]

end SynchronousBinary.ClockPartition
