import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Algebra.Star.Unitary

/-! The two trace Hilbert spaces used in the final extension in Lemma 17.1.
The algebra is allowed to be an algebraic tracial quotient without a
specified operator norm. Only the vector space carries a metric here. -/
noncomputable section
set_option autoImplicit false
namespace SynchronousBinary.Tsirelson.Extend
open Filter
open scoped Topology InnerProductSpace

structure Geometry {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (τ : A →ₗ[ℂ] ℂ) (ι : A →ₗ[ℂ] H) : Prop where
  inner_eq : ∀ a b, ⟪ι a, ι b⟫_ℂ = τ (star a * b)
  cyclic : ∀ a b, τ (a*b) = τ (b*a)
  left : ∀ x, ∃ T : H →L[ℂ] H, ∀ y, T (ι y) = ι (x*y)

namespace Geometry

variable {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {τ : A →ₗ[ℂ] ℂ} {ι : A →ₗ[ℂ] H} (g : Geometry τ ι)

include g
theorem norm_sq (a : A) : ‖ι a‖^2 = (τ (star a * a)).re := by
  rw [← g.inner_eq]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

theorem dist_sq (a b : A) : dist (ι a) (ι b) ^ 2 = (τ (star (a-b) * (a-b))).re := by
  rw [dist_eq_norm, ← map_sub, g.norm_sq]

theorem star_isometry (x y : A) : dist (ι (star x)) (ι (star y)) = dist (ι x) (ι y) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [g.dist_sq, g.dist_sq, ← star_sub, star_star, g.cyclic]

theorem right_isometry (x y : A) (u : unitary A) :
    dist (ι (x * u.val)) (ι (y * u.val)) = dist (ι x) (ι y) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [g.dist_sq, g.dist_sq, ← sub_mul, star_mul, mul_assoc,
    g.cyclic (star u.val), mul_assoc, mul_assoc, u.property.2, mul_one]

theorem tendsto_trace {v : ℕ → A} {a : A}
    (h : Tendsto (fun n => ι (v n)) atTop (𝓝 (ι a))) :
    Tendsto (fun n => τ (v n)) atTop (𝓝 (τ a)) := by
  have h1 := (tendsto_const_nhds (x := ι 1)).inner (𝕜 := ℂ) h
  simpa only [g.inner_eq, star_one, one_mul] using h1

theorem tendsto_star {v : ℕ → A} {a : A}
    (h : Tendsto (fun n => ι (v n)) atTop (𝓝 (ι a))) :
    Tendsto (fun n => ι (star (v n))) atTop (𝓝 (ι (star a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [g.star_isometry]
  exact tendsto_iff_dist_tendsto_zero.mp h

theorem tendsto_mul {v : ℕ → A} {w : ℕ → unitary A} {a b : A}
    (hv : Tendsto (fun n => ι (v n)) atTop (𝓝 (ι a)))
    (hw : Tendsto (fun n => ι (w n).val) atTop (𝓝 (ι b))) :
    Tendsto (fun n => ι (v n * (w n).val)) atTop (𝓝 (ι (a*b))) := by
  obtain ⟨T, hT⟩ := g.left a
  have ha : Tendsto (fun n => ι (a * (w n).val)) atTop (𝓝 (ι (a*b))) := by
    simpa only [Function.comp_def, hT] using (T.continuous.tendsto _).comp hw
  rw [tendsto_iff_dist_tendsto_zero] at hv ha ⊢
  have h := hv.add ha
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => dist_nonneg) ?_
  intro n
  exact (dist_triangle _ (ι (a * (w n).val)) _).trans_eq (by rw [g.right_isometry])

end Geometry
end SynchronousBinary.Tsirelson.Extend
