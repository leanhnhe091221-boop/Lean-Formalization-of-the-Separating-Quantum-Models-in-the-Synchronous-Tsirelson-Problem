import SynchronousBinary.Tsirelson.PermuteReal

/-! Reflection axes in either the symmetric or the rational basis. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open Polynomial Matrix
set_option maxHeartbeats 1800000

variable {ι J : Type*}

structure Reflection (D : ι → ℝ) (A : Matrix ι ι ℝ) (a b : J → ι) where
  u : ℝ
  h : ℝ
  x : J → ℝ
  hu : u ≠ 0
  hh : h ≠ 0
  hx : ∀ i, x i ≠ 0
  hi : Function.Injective (fun i => x i ^ 2)
  diff : ∀ i, a i ≠ b i
  pair : ∀ i j k, j = a i ∨ j = b i → k ≠ a i → k ≠ b i → A j k = 0
  single : ∀ j, (∀ i, j ≠ a i ∧ j ≠ b i) → ∀ k, k ≠ j → A j k = 0
  base : ∀ i, D (a i) - D (b i) = 2 * (u * x i)
  slope : ∀ i, A (a i) (a i) - A (b i) (b i) = 2 * (h / x i)
  pos : ∀ i, 0 < A (a i) (b i) * A (b i) (a i)

private theorem disc_identity {A B E D t y q : ℂ[X]}
    (ht : A + D = 2 * t) (hy : A - D = 2 * y) (hq : B * E = q) :
    t ^ 2 - (A * D - B * E) = y ^ 2 + q := by
  apply mul_left_cancel₀ (show (4 : ℂ[X]) ≠ 0 from by norm_num)
  linear_combination -(A + D + 2 * t) * ht + (A - D + 2 * y) * hy + 4 * hq

variable {F R : Type*} [Field F] [CharZero F] [CommRing R] [DecidableEq ι]
    {D : ι → ℝ} {A : Matrix ι ι ℝ} {a b : J → ι}

def Reflection.axis (E : Reflection D A a b)
    (M : Matrix ι ι R) (φ : R →+* F[X]) (hφ : Function.Surjective φ)
    (τ : F →+* ℝ)
    (he : ∀ i j, (φ (M i j)).map τ =
      C (if i = j then D i else 0) + C (A i j) * X) : Axis M a b φ := by
  let c := fun i => C (2⁻¹ : F) * (φ (M (a i) (a i)) + φ (M (b i) (b i)))
  let p := fun i => c i ^ 2 - (φ (M (a i) (a i)) * φ (M (b i) (b i)) -
      φ (M (a i) (b i)) * φ (M (b i) (a i)))
  let T := (Polynomial.mapRingHom Complex.ofRealHom).comp (Polynomial.mapRingHom τ)
  have hT (i j) : T (φ (M i j)) =
      C ((if i = j then D i else 0 : ℝ) : ℂ) + C (A i j : ℂ) * X := by
    change ((φ (M i j)).map τ).map Complex.ofRealHom = _
    rw [he,Polynomial.map_add,Polynomial.map_mul,map_X,map_C,map_C]
    rfl
  have ht (i) : φ (M (a i) (a i)) + φ (M (b i) (b i)) = 2 * c i := by
    have h2 : 2 * C (2⁻¹ : F) = (1 : F[X]) := by
      simpa only [map_mul,map_ofNat,map_one] using congrArg (C : F →+* F[X])
        (mul_inv_cancel₀ (show (2 : F) ≠ 0 by norm_num))
    rw [show c i = _ from rfl,← mul_assoc,h2,one_mul]
  have hz (i j) (hij : i ≠ j) (ha : A i j = 0) : φ (M i j) = 0 := by
    apply Polynomial.map_injective τ τ.injective
    simp [he,hij,ha]
  refine ⟨hφ,T,p,c,E.diff,?_,?_,?_,ht,fun i => by simp [p]⟩
  · have hd (i) : T (p i) = disc ((E.u * E.x i : ℝ) : ℂ) ((E.h / E.x i : ℝ) : ℂ)
        ((A (a i) (b i) * A (b i) (a i) : ℝ) : ℂ) := by
      unfold p disc
      simp only [map_sub,map_pow,map_mul]
      apply disc_identity
      · simpa only [map_add,map_mul,map_ofNat] using congrArg T (ht i)
      · rw [hT,hT,if_pos rfl,if_pos rfl]
        have hd := congrArg (fun y : ℝ => C (y : ℂ)) (E.base i)
        have hs := congrArg (fun y : ℝ => C (y : ℂ)) (E.slope i)
        simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,
          map_sub,map_mul,map_ofNat] at hd hs ⊢
        linear_combination hd + X * hs
      · rw [hT,hT,if_neg (E.diff i),if_neg (E.diff i).symm]
        simp only [Complex.ofReal_zero,map_zero,zero_add,Complex.ofReal_mul,map_mul]
        ring
    simp_rw [hd]
    exact isolated_reflection_disc E.u E.h E.x _ E.hu E.hh E.hx E.pos E.hi
  · intro i j k hj ha hb
    exact hz j k (by rcases hj with rfl | rfl; exact ha.symm; exact hb.symm)
      (E.pair i j k hj ha hb)
  · intro j hj k hk
    exact hz j k hk.symm (E.single j hj k hk)

end SynchronousBinary.Tsirelson.Permute
