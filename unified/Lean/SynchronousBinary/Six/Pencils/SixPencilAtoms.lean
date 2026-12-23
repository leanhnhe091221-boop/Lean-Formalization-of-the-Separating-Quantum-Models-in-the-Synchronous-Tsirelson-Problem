import SynchronousBinary.Six.Analysis.SixMarkedMoments

/-! Recovering selected blocks by specializing the two independent pencil variables.
On the direction `aᵢ⁻¹ A + bⱼ⁻¹ B` exactly the two selected atoms coincide at one.
The quadratic coefficient at their common pole gives the cross term by polarization.
This is a finite polynomial version of the two-resolvent-variable calculation. -/
noncomputable section
namespace SynchronousBinary.Six
open Polynomial
open scoped Polynomial
variable {I A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]

def PencilLaws (τ : A →ₗ[ℝ] ℝ) (σ : B →ₗ[ℝ] ℝ) (a b c : A) (a' b' c' : B) : Prop :=
  ∀ u v s : ℝ, SameMoments τ σ (u • a + v • b + s • c) (u • a' + v • b' + s • c')

/-- In particular the target has the *same* joint finite diagonal description of
its first two coordinates. No commutation of those coordinates is assumed. -/
theorem copy_pencil_diagonal [StarRing B] [StarModule ℝ B] [Fintype I]
    (F : (I → ℝ) →ₐ[ℝ] A) (a b : I → ℝ) (hab : Function.Injective (a+b)) (c : A)
    (a' b' c' : B) (ha' : IsSelfAdjoint a') (hb' : IsSelfAdjoint b')
    (τ : A →ₗ[ℝ] ℝ) (σ : B →ₗ[ℝ] ℝ) (hτ : ∀ x y, τ (x*y) = τ (y*x))
    (hσ : ∀ x y, σ (x*y) = σ (y*x)) (hf : FaithfulSquares σ)
    (h : PencilLaws τ σ (F a) (F b) c a' b' c') :
    ∃ G : (I → ℝ) →ₐ[ℝ] B, G a = a' ∧ G b = b' ∧ (∀ x, IsSelfAdjoint (G x)) ∧
      ∀ x, τ (F x) = σ (G x) := by
  have hd : SameMoments τ σ (F (a+b)) (a'+b') := by simpa using h 1 1 0
  obtain ⟨G, hG, hsa, htrace, hpoly⟩ := exists_spectral_copy F (a+b) hab (a'+b')
    (ha'.add hb') τ σ hf hd
  have line (s : ℝ) : SameMoments τ σ (F (a+b) + s • F a) (a'+b'+s • a') := by
    simpa only [map_add, add_smul, one_smul, zero_smul, add_zero, add_right_comm]
      using h (1+s) 1 0
  obtain ⟨p, hp, hp'⟩ := hpoly a
  have ha : G a = a' := hp'.symm.trans (recover_polynomial_coordinate hτ hσ hf
    (ha'.add hb') ha' line (by simpa using h 1 0 0 2) p hp)
  exact ⟨G, ha, add_left_cancel (a := a') (by simpa only [map_add, ha] using hG), hsa, htrace⟩

/-- Indicator of the λ-eigenspace of a finite diagonal. -/
def hit (d : I → ℝ) (l : ℝ) (i : I) : ℝ := if d i = l then 1 else 0

variable [Fintype I]

private def selector (d : I → ℝ) (l : ℝ) : ℝ[X] :=
  Lagrange.basis (insert l (Finset.univ.image d)) id l

private theorem eval_selector (d : I → ℝ) (l : ℝ) (i : I) :
    (selector d l).eval (d i) = hit d l i := by
  classical
  by_cases hi : d i = l
  · simpa only [selector, hit, hi, if_pos rfl, ite_true, id_eq] using
      (Lagrange.eval_basis_self (v := id) Function.injective_id.injOn
        (Finset.mem_insert_self l (Finset.univ.image d)))
  · have ht : d i ∈ insert l (Finset.univ.image d) := by simp
    simpa only [selector, hit, if_neg hi, id_eq] using
      (Lagrange.eval_basis_of_ne (v := id) (Ne.symm hi) ht)

omit [Fintype I] in
private theorem hit_annihilates (F : (I → ℝ) →ₐ[ℝ] A) (d : I → ℝ) (l : ℝ) :
    F (hit d l) * (F d - algebraMap ℝ A l) = 0 ∧ (F d - algebraMap ℝ A l) * F (hit d l) = 0 := by
  have zero : hit d l * (d - algebraMap ℝ (I → ℝ) l) = 0 := by
    funext i
    by_cases hi : d i = l <;> simp [hit, hi, Pi.algebraMap_apply]
  rw [← F.commutes, ← map_sub, ← map_mul, ← map_mul, mul_comm _ (hit d l), zero, map_zero]
  exact ⟨rfl, rfl⟩

theorem pole_block_square (F : (I → ℝ) →ₐ[ℝ] A) (G : (I → ℝ) →ₐ[ℝ] B)
    (a b : I → ℝ) {c : A} {c' : B} {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ}
    (h : PencilLaws τ σ (F a) (F b) c (G a) (G b) c') (u v l : ℝ) :
    let d := u • a + v • b
    let e := hit d l
    τ ((F e * c * F e)^2) = σ ((G e * c' * G e)^2) := by
  dsimp only
  let d := u • a + v • b
  let p := selector d l
  have line (s : ℝ) : SameMoments τ σ (F d + s • c) (G d + s • c') := by
    simpa only [d, map_add, map_smul] using h u v s
  have ha : aeval (F d) p = F (hit d l) := by simp only [aeval_diagonal, p, eval_selector]
  have hb : aeval (G d) p = G (hit d l) := by simp only [aeval_diagonal, p, eval_selector]
  have hF := hit_annihilates F d l
  have hG := hit_annihilates G d l
  simpa only [ha, hb] using same_compressed_square line l p (ha ▸ hF.1) (ha ▸ hF.2)
    (hb ▸ hG.1) (hb ▸ hG.2)

end SynchronousBinary.Six
