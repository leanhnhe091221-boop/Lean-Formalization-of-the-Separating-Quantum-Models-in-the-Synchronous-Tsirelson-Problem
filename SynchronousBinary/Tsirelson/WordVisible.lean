import SynchronousBinary.Tsirelson.WordField
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Star.StarProjection

/-! A matched five-projection moment matrix preserves the constraint (9.3)
and the full pairing with (9.1). Here c denotes b − tρ. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace SynchronousBinary.Tsirelson.Word

variable {R S : Type*} [Ring R] [Ring S] [Algebra ℝ R] [Algebra ℝ S]

def sym (p : R) := p + p - 1

omit [Algebra ℝ R] in
theorem sym_sq (p : R) (hp : p*p = p) : sym p * sym p = 1 := by
  unfold sym
  noncomm_ring [hp]

def plus (P : Fin 5 → R) (w : Fin 4 → ℝ) (i j : Fin 4) :=
  w i • sym (P i.castSucc) + w j • sym (P j.castSucc)
def minus (P : Fin 5 → R) (w : Fin 4 → ℝ) (i j : Fin 4) :=
  w i • sym (P i.castSucc) - w j • sym (P j.castSucc)

def face (P : Fin 5 → R) (w : Fin 4 → ℝ) (c t : ℝ) : Prop :=
  plus P w 0 1 + plus P w 2 3 = c • (1:R) + t • P 4

def field (P : Fin 5 → R) (w : Fin 4 → ℝ) (a₂ a₁ u v z : ℝ) : R :=
  a₂ • (plus P w 0 1)^2 + a₁ • plus P w 0 1 +
  u • minus P w 0 1 + v • minus P w 2 3 +
  z • (minus P w 0 1 * minus P w 2 3 + minus P w 2 3 * minus P w 0 1)

theorem field_pair (P : Fin 5 → R) (w : Fin 4 → ℝ) (i j : Fin 4)
    (hp : ∀ l, P l * P l = P l) :
    plus P w i j * minus P w i j + minus P w i j * plus P w i j =
      (2 * (w i ^ 2 - w j ^ 2)) • (1:R) :=
  (pair_relation _ _ _ _ (sym_sq _ (hp i.castSucc)) (sym_sq _ (hp j.castSucc))).1

theorem pair_cube (τ : R →ₗ[ℝ] ℝ) (cyc : ∀ x y, τ (x*y) = τ (y*x))
    (P : Fin 5 → R) (w : Fin 4 → ℝ) (i j : Fin 4) (hp : ∀ l, P l * P l = P l) :
    τ ((plus P w i j)^3) =
      (w i ^ 3 + 3*w i*w j^2) * τ (sym (P i.castSucc)) +
      (w j ^ 3 + 3*w j*w i^2) * τ (sym (P j.castSucc)) :=
  symmetry_pair_cube τ cyc _ _ _ _ (sym_sq _ (hp i.castSucc)) (sym_sq _ (hp j.castSucc))

variable (τ : R →ₗ[ℝ] ℝ) (σ : S →ₗ[ℝ] ℝ) (P : Fin 5 → R) (Q : Fin 5 → S)
    (w : Fin 4 → ℝ) (c t : ℝ)

/-- The residual and its square can be computed in the original moment
coordinates, without any higher-order data. -/
theorem residual_square
    (h₁ : τ 1 = σ 1) (hd : ∀ i, τ (P i) = σ (Q i))
    (h : ∀ i j, τ (P i * P j) = σ (Q i * Q j)) :
    let X := plus P w 0 1 + plus P w 2 3 - (c • (1:R) + t • P 4)
    let Y := plus Q w 0 1 + plus Q w 2 3 - (c • (1:S) + t • Q 4)
    τ (X * X) = σ (Y * Y) := by
  simp only [plus, sym, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, map_add, map_sub, map_smul, h₁, hd, h]

theorem visible_field [StarRing R] [StarRing S] [StarModule ℝ S]
    (hτ : τ 1 = 1) (hσ : σ 1 = 1)
    (cyc : ∀ x y, τ (x*y) = τ (y*x)) (cyc' : ∀ x y, σ (x*y) = σ (y*x))
    (faith : ∀ x, σ (star x * x) = 0 → x = 0)
    (hp : ∀ i, IsStarProjection (P i)) (hq : ∀ i, IsStarProjection (Q i))
    (h : ∀ i j, τ (P i * P j) = σ (Q i * Q j)) (ht : t ≠ 0)
    (hf : face P w c t) :
    face Q w c t ∧ ∀ a₂ a₁ u v z : ℝ,
      τ (P 4 * field P w a₂ a₁ u v z) = σ (Q 4 * field Q w a₂ a₁ u v z) := by
  have hp' (i) := (hp i).isIdempotentElem.eq
  have hq' (i) := (hq i).isIdempotentElem.eq
  have h₁ : τ 1 = σ 1 := hτ.trans hσ.symm
  have hd (i) : τ (P i) = σ (Q i) := by
    simpa only [hp' i, hq' i] using h i i
  have hf' : face Q w c t := by
    let Y := plus Q w 0 1 + plus Q w 2 3 - (c • (1:S) + t • Q 4)
    have hs : star Y = Y := by
      have sa (i) := (hq i).isSelfAdjoint.star_eq
      simp only [Y, plus, sym, star_add, star_sub, star_smul, star_trivial, sa, star_one]
    apply sub_eq_zero.mp
    apply faith Y
    rw [hs]
    have hh := residual_square τ σ P Q w c t h₁ hd h
    dsimp only at hh
    unfold face at hf
    rw [hf, sub_self, zero_mul, map_zero] at hh
    exact hh.symm
  refine ⟨hf', fun a₂ a₁ u v z => ?_⟩
  have hA : τ (P 4 * (plus P w 0 1)^2) = σ (Q 4 * (plus Q w 0 1)^2) := by
    rw [recover_square τ cyc _ _ _ (hp' 4) c t ht hf,
        recover_square σ cyc' _ _ _ (hq' 4) c t ht hf',
        pair_cube τ cyc _ _ _ _ hp', pair_cube τ cyc _ _ _ _ hp',
        pair_cube σ cyc' _ _ _ _ hq', pair_cube σ cyc' _ _ _ _ hq']
    simp only [sq, plus, sym, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, map_add, map_sub, map_smul, h₁, hd, h]
  have hG : τ (P 4 * (minus P w 0 1 * minus P w 2 3 + minus P w 2 3 * minus P w 0 1)) =
      σ (Q 4 * (minus Q w 0 1 * minus Q w 2 3 + minus Q w 2 3 * minus Q w 0 1)) := by
    rw [recover_mixed τ cyc _ _ _ _ _ _ _ c t ht (field_pair P w 0 1 hp')
          (field_pair P w 2 3 hp') hf,
        recover_mixed σ cyc' _ _ _ _ _ _ _ c t ht (field_pair Q w 0 1 hq')
          (field_pair Q w 2 3 hq') hf']
    simp only [minus, sym, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, map_add, map_sub, map_smul, h₁, hd, h]
  unfold field
  rw [mul_add, map_add, mul_smul_comm, map_smul, mul_add (Q 4), map_add,
      mul_smul_comm z, map_smul, hG]
  simp only [mul_add, mul_smul_comm, map_add, map_smul, hA]
  simp only [plus, minus, sym, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, map_add, map_sub, map_smul, hd, h]

end SynchronousBinary.Tsirelson.Word
