import SynchronousBinary.Tsirelson.HornRankPacket
import SynchronousBinary.Tsirelson.HornRankExtend

/-! Near full column rank implies approximate semistability of finite
flags. The flags have exactly equally spaced dimensions even if some
scalar columns are dependent. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open Matrix
open scoped ComplexOrder

open Module
variable {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {D : ℕ} {η : ℝ}
namespace FlagRank
variable {G : Type} [Fintype G] [DecidableEq G]

theorem packet_bound (hpolar : MatrixPolar B)
    (τ : B →ₚ[ℂ] ℂ) (h₁ : τ 1 = 1) (ht : ∀ x y, τ (x*y) = τ (y*x))
    (E : Fin 3 → Fin (D+1) → B) (hE : ∀ j a, IsStarProjection (E j a))
    (ho : ∀ j a b, a ≠ b → E j a * E j b = 0) (U : Matrix (Fin D × G) (Col D G) ℂ)
    (h : ∀ K : Matrix (Col D G) (Col D G) B, IsStarProjection K → K * dom E G = K →
      Matrix.of (fun i j => U i j • cuts E j.1) * K = 0 →
      mass τ K ≤ η * D * Fintype.card G)
    (S : Atom D → Sub (Col D G)) (hs : ∀ a, S a ≤ source D G a.1 a.2.val)
    (W : Sub (Fin D × G)) (hw : ∀ a, ∀ x ∈ S a, Matrix.toEuclideanLin U x ∈ W) :
    ∑ a : Atom D, (τ (E a.1 a.2)).re * finrank ℂ (S a) ≤
      (finrank ℂ W : ℝ) + η * D * Fintype.card G := by
  let T := Matrix.of fun i j => U i j • cuts E j.1
  obtain ⟨K,hk,hkp,hz,hb⟩ := rectangular hpolar τ ht T (packet_proj E hE ho S hs)
    (lift_proj (proj_isProjection W) (IsStarProjection.one (R:=B)))
    (packet_image E hE ho S hs U W hw)
  have hkd : K * dom E G = K := by
    calc
      _ = K * packet E S * dom E G := by rw [hkp]
      _ = K := by rw [Matrix.mul_assoc,packet_dom E hE ho S hs,hkp]
  rw [packet_mass,lift_mass τ _ _ (proj_trace W),h₁,Complex.one_re,one_mul] at hb
  exact hb.trans (add_le_add le_rfl (h K hk hkd hz))

lemma build_flag (U : Matrix (Fin D × G) (Col D G) ℂ) (j : Fin 3) :
    ∃ V : ℕ → Sub (Fin D × G), Monotone V ∧
      ∀ p, p ≤ D → (source D G j p).map (Matrix.toEuclideanLin U) ≤ V p ∧
        finrank ℂ (V p) = p * Fintype.card G := by
  have hd : finrank ℂ (EuclideanSpace ℂ (Fin D × G)) = D * Fintype.card G := by simp
  apply extend hd
  · exact fun _ _ hp => Submodule.map_mono (source_mono j hp)
  · intro p hp
    rw [← source_finrank (D:=D) (G:=G) j p hp]
    exact Submodule.finrank_map_le _ _

end FlagRank

open FlagRank

/-- Complete the scalar image spaces to exact flags. For each test W,
take the inverse image of W inside each corresponding source space.
Any missing scalar rank is thus counted as extra inverse-image dimension. -/
theorem precise_flags (hpolar : MatrixPolar B)
    (τ : B →ₚ[ℂ] ℂ) (h₁ : τ 1 = 1) (ht : ∀ x y, τ (x*y) = τ (y*x))
    (E : Fin 3 → Fin (D+1) → B) (hE : ∀ j a, IsStarProjection (E j a))
    (ho : ∀ j a b, a ≠ b → E j a * E j b = 0)
    (h : BlockRank τ (fun q : Fin 3 × Fin D =>
      ∑ a : Fin (D+1), if q.2.val < a.val then E q.1 a else 0) η) :
    PreciseFlags τ E η := by
  obtain ⟨G,hG,hdG,hnG,U,hU⟩ := h
  choose V hv hv' using build_flag U
  refine ⟨G,hG,hdG,hnG,V,hv,fun j p hp => (hv' j p hp).2,?_⟩
  intro W
  let S := fun a : Atom D => source D G a.1 a.2.val ⊓ W.comap (Matrix.toEuclideanLin U)
  have hb := packet_bound (η:=η) hpolar τ h₁ ht E hE ho U hU S
    (fun _ => inf_le_left) W (fun _ _ hx => hx.2)
  rw [Fintype.sum_prod_type] at hb
  refine le_trans ?_ hb
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (map_nonneg τ (hE j a).nonneg).1
  apply Nat.cast_le.mpr
  obtain ⟨hle,hr⟩ := hv' j a.val (Nat.le_of_lt_succ a.isLt)
  exact preimage_dim _ _ _ W hle
    ((source_finrank j _ (Nat.le_of_lt_succ a.isLt)).trans hr.symm)

end SynchronousBinary.Tsirelson.Weighted.Horn
