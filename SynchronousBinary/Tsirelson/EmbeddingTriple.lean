import SynchronousBinary.Tsirelson.EmbeddingRepresentation
import Mathlib.Tactic.FinCases

/-! §17. Starting with pairwise approximability in M₃(N), construct a
representation of **any** countable unitary group in a corner of trace
one third in an actual tracial matrix limit. This theorem concerns real
parts of traces. It does not assert the complex orientation step. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson
open Filter MatrixAnalysis Corners
open scoped Topology MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

namespace SpectralTest
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

abbrev M3 (A : Type*) := Matrix (Fin 3) (Fin 3) A

def corner (i : Fin 3) : M3 A := Matrix.single i i 1

def link (i j : Fin 3) (u : unitary A) : M3 A := Matrix.single i j u.val

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem corner_projection (i : Fin 3) : IsStarProjection (corner (A := A) i) := by
  constructor
  · change corner i * corner i = corner (A := A) i
    rw [corner,Matrix.single_mul_single_same,one_mul]
  · change star (corner i) = corner (A := A) i
    rw [corner,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,star_one]

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem link_arrow (i j : Fin 3) (u : unitary A) : Arrow (corner i) (corner j) (link i j u) := by
  constructor <;> simp only [corner,link,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single,
    Matrix.single_mul_single_same,u.property.1,u.property.2,one_mul,mul_one]

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem link_square (u v : unitary A) :
    let H := triangle (link 0 1 u) (link 1 2 v) (link 0 2 (u*v))
    H * H = 1+1+H := by
  have hu (x : A) : star u.val * (u.val*x) = x := by rw [←mul_assoc,u.property.1,one_mul]
  have hv (x : A) : v.val * (star v.val*x) = x := by rw [←mul_assoc,v.property.2,one_mul]
  intro H
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [H,triangle,link,Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_succ,
      Matrix.single,u.property.1,u.property.2,v.property.1,v.property.2,hu,hv,mul_assoc]

omit [StarRing A] [StarModule ℝ A] in
def tripleTrace (τ : A →ₗ[ℝ] ℝ) : M3 A →ₗ[ℝ] ℝ where
  toFun X := (∑ l, τ (X l l)) / 3
  map_add' X Y := by simp [Finset.sum_add_distrib,add_div]
  map_smul' c X := by simp [← Finset.mul_sum,mul_div_assoc]

omit [StarModule ℝ A] in
theorem link_trace (τ : A →ₗ[ℝ] ℝ) (hs : ∀ x, τ (star x) = τ x) (u : unitary A) :
    tripleTrace τ (sym (link 0 1 u) * sym (link 0 1 1)) = 2 * τ u.val / 3 := by
  change (∑ i, τ ((sym (link 0 1 u) * sym (link 0 1 (1 : unitary A)) : M3 A) i i)) / 3 = _
  simp [sym,link,Fin.sum_univ_succ,Matrix.single,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,hs,two_mul]

end SpectralTest
open SpectralTest

theorem triple_real_representation {A Γ : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    [Monoid Γ] [Countable Γ] (ρ : Γ →* unitary A)
    (τ : A →ₗ[ℝ] ℝ) (hτ : τ 1 = 1) (hs : ∀ x, τ (star x) = τ x)
    (h : ∀ (n : ℕ) (P : Fin n → M3 A), (∀ i, IsStarProjection (P i)) →
      MatrixApproximable (fun i j => (∑ l, τ ((P i * P j) l l)) / 3)) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
      (P : MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ))
      (U : Γ → MatrixTracialQuotient d (hyperfilter ℕ : Filter ℕ)),
      IsStarProjection P ∧ realUltratrace d hd P = 1/3 ∧ U 1=P ∧
      (∀ u, Arrow P P (U u)) ∧ (∀ u v, U (u*v) = U u * U v) ∧
      ∀ u, 3 * realUltratrace d hd (U u) = τ (ρ u).val := by
  have hc (i j : Fin 3) (hij : i ≠ j) : corner (A := A) i * corner j = 0 :=
    Matrix.single_mul_single_of_ne _ _ _ _ hij _
  have htr : tripleTrace τ 1 = 1 := by
    change (∑ l, τ ((1 : M3 A) l l)) / 3 = 1
    simp [hτ]
  obtain ⟨d,hd,P,U,hP,ht,hU,ha,hm,hu⟩ :=
    transfer_triangle (corner_projection 0) (corner_projection 1) (corner_projection 2)
      (hc _ _ (by decide)) (hc _ _ (by decide)) (hc _ _ (by decide))
      (fun u => link 0 1 (ρ u)) (fun u => link 1 2 (ρ u)) (fun u => link 0 2 (ρ u))
      (fun u => link_arrow _ _ _) (fun u => link_arrow _ _ _) (fun u => link_arrow _ _ _)
      (fun u v => by rw [map_mul]; exact link_square _ _) htr h
  refine ⟨d,hd,P,U,hP,?_,hU,ha,hm,?_⟩
  · rw [ht]
    change (∑ l, τ ((corner (A := A) 0) l l)) / 3 = 1/3
    simp [corner,Matrix.single,Fin.sum_univ_succ,hτ]
  · intro u
    have he := hu u
    rw [map_one,link_trace τ hs] at he
    linarith

end SynchronousBinary.Tsirelson
