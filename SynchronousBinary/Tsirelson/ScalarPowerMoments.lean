import SynchronousBinary.Tsirelson.ScalarPowerWords
import SynchronousBinary.Tsirelson.ScalarScore

/-! ## All three moment arrays on a pure-power face -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
namespace Pure
open Finset
variable {A I : Type*} {c : I → ℝ} {H η r : ℝ}
  [Fintype (Lower c H)] [Fintype (TopWord c H)] [DecidableEq I]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (F : Frame c H η A) (p : I → ℕ)
  (top : ∀ i, p i ≠ 0 → (p i : ℝ) * c i = H)
  (only : ∀ w, cost c w = H → ∃ i, w = List.replicate (p i) i)

variable (σ : A →ₗ[ℝ] ℝ) (unit : σ F.e = 1) (cyc : ∀ a b, σ (a*b) = σ (b*a)) (hr : 0 < r)

include top only unit cyc hr in
theorem frame_linear (i : I) :
    (r • σ) (X (F.W r) i) = r^2 *
      ((∑ u, below c H i u) + p i * σ (X (powerColumn F p) i)) := by
  rw [F.score_X σ cyc hr]
  simp only [G_diagonal F p top only,map_add,map_smul,smul_eq_mul,unit,mul_one,
    sum_add_distrib,← Finset.sum_mul,path_count,prefixes_card]

include top only unit cyc hr in
theorem frame_outer (i j : I) :
    let a := below c H
    let P := prefixes c F.hc H p top
    let U := powerColumn F p
    (r • σ) (X (F.W r) i * X (F.W r) j) = r^3 *
      ((∑ u, a i u * a j u) + mixed a P i j * σ (X U i) +
        mixed a P j i * σ (X U j) + (P i ∩ P j).card * σ (X U i * X U j)) := by
  intro a P U
  have left (k) : F.e * X U k = X U k := by
    have e : F.e * U k = U k := by
      unfold U powerColumn
      split
      · exact mul_zero _
      · simpa only [star_mul,F.ep.isSelfAdjoint.star_eq] using
          congrArg star (F.right (List.replicate (p k) k))
    rw [X,← mul_assoc,e]
  have right (k) : X U k * F.e = X U k := by
    simpa only [X,star_mul,star_star,F.ep.isSelfAdjoint.star_eq] using congrArg star (left k)
  have expand (u : Lower c H) :
      σ (F.G (i::u.val) (i::u.val) * F.G (j::u.val) (j::u.val)) =
      a i u * a j u + (onPath P i u * a j u) * σ (X U i) +
      (onPath P j u * a i u) * σ (X U j) +
      (onPath P i u * onPath P j u) * σ (X U i * X U j) := by
    rw [G_diagonal F p top only,G_diagonal F p top only]
    change σ ((a i u • F.e + onPath P i u • X U i) *
      (a j u • F.e + onPath P j u • X U j)) = _
    simp only [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,left,right,F.ep.isIdempotentElem.eq,
      map_add,map_smul,smul_eq_mul,unit]
    ring
  rw [F.score_X2 σ cyc hr]
  have collapse (u : Lower c H) :
      (∑ v : Lower c H, σ (F.G (i::u.val) (i::v.val) * F.G (j::v.val) (j::u.val))) =
      σ (F.G (i::u.val) (i::u.val) * F.G (j::u.val) (j::u.val)) := by
    rw [sum_eq_single u]
    · intro v _ ne
      rw [G_lateral F p only i u v ne.symm,zero_mul,map_zero]
    · exact fun h => (h (mem_univ _)).elim
  simp only [collapse,expand,sum_add_distrib,← Finset.sum_mul,mixed,path_overlap]

include top only cyc hr in
theorem frame_inner (i j : I) (ne : i ≠ j) :
    (r • σ) (Y (F.W r) i * Y (F.W r) j) =
      r^3 * σ (Y (powerColumn F p) i * Y (powerColumn F p) j) := by
  let U := powerColumn F p
  let b := σ (blocks U i j * blocks U j i)
  have cross (u v : Lower c H) :
      σ (F.G (i::u.val) (j::v.val) * F.G (j::v.val) (i::u.val)) =
      if cost c (i::u.val) = H then (if cost c (j::v.val) = H then b else 0) else 0 := by
    rw [G_distinct F p only i j ne,G_distinct F p only j i ne.symm]
    by_cases h : cost c (i::u.val) = H <;> by_cases k : cost c (j::v.val) = H <;>
      simp [h,k,b,U]
  rw [F.score_Y2 σ cyc hr,(trace_moments σ cyc _ i j).2.2]
  have rows (u : Lower c H) :
      (∑ v : Lower c H, σ (F.G (i::u.val) (j::v.val) * F.G (j::v.val) (i::u.val))) =
      if cost c (i::u.val) = H then (if p j = 0 then 0 else b) else 0 := by
    by_cases h : cost c (i :: u.val) = H
    · simp only [cross,if_pos h,sum_last p top only F.hc]
    · simp only [cross,if_neg h,sum_const_zero]
  simp only [rows,sum_last p top only F.hc]
  by_cases a : p i = 0 <;> by_cases b' : p j = 0 <;>
    simp [a,b',b,U,blocks,powerColumn]

end Pure
end SynchronousBinary.Tsirelson.ScalarTrace
