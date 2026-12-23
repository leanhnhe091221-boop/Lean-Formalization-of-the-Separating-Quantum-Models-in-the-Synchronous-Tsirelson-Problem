import SynchronousBinary.Six.Pencils.SixPencilCompression
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The three-pole tangent argument. Clearing the three denominators gives a
quadratic curve. Agreement on its tangent planes implies agreement of every
pencil moment. We use univariate polynomial uniqueness twice instead of an
inverse-function theorem in three variables. -/
noncomputable section
namespace SynchronousBinary.Six
open Polynomial
open scoped Polynomial
variable {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]

def lin3 (x y z : A) (a b c : ℝ) : A := a • x + b • y + c • z

def curve (x y z : A) (t : ℝ) := lin3 x y z 1 t (t^2)

def tangent (y z : A) (t : ℝ) := y + (2*t) • z

theorem tangent_coordinates (x y z : A) (a b t : ℝ) :
    a • curve x y z t + b • tangent y z t = lin3 x y z a (a*t+b) (a*t^2+2*b*t) := by
  unfold curve tangent lin3
  module

/-- If the moments on each tangent plane agree, every real combination of the
three coefficients has the same moments. The axes are included. -/
theorem tangent_planes_determine_moments {τ : A →ₗ[ℝ] ℝ} {σ : B →ₗ[ℝ] ℝ}
    (x y z : A) (x' y' z' : B)
    (h : ∀ a b t : ℝ, SameMoments τ σ (a • curve x y z t + b • tangent y z t)
      (a • curve x' y' z' t + b • tangent y' z' t)) (a b c : ℝ) :
    SameMoments τ σ (lin3 x y z a b c) (lin3 x' y' z' a b c) := by
  intro k
  have positive (u v w : ℝ) (hu : 0 < u) : τ (lin3 x y z u v w ^ k) = σ (lin3 x' y' z' u v w ^ k) := by
    let p := linearP (u • x + v • y) z ^ k
    let q := linearP (u • x' + v • y') z' ^ k
    have ev (r : ℝ) : (tracePoly τ p).eval r = τ (lin3 x y z u v r ^ k) := by
      simp only [tracePoly_eval, p, map_pow, atReal_linearP, lin3]
    have ev' (r : ℝ) : (tracePoly σ q).eval r = σ (lin3 x' y' z' u v r ^ k) := by
      simp only [tracePoly_eval, q, map_pow, atReal_linearP, lin3]
    have he : tracePoly τ p = tracePoly σ q := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.Iio_infinite (0 : ℝ)).mono
      intro r hr
      have hr' : r < 0 := hr
      let t := (v + Real.sqrt (v^2 - u*r))/u
      have disc : 0 ≤ v^2-u*r := by nlinarith [mul_neg_of_pos_of_neg hu hr']
      have root : u*t^2 + 2*(v-u*t)*t = r := by
        dsimp [t]
        field_simp
        nlinarith [Real.sq_sqrt disc]
      have law := h u (v-u*t) t k
      rw [tangent_coordinates, tangent_coordinates, root, show u*t+(v-u*t)=v by ring] at law
      exact (ev r).trans (law.trans (ev' r).symm)
    rw [← ev, ← ev', he]
  let p := linearP (b • y + c • z) x ^ k
  let q := linearP (b • y' + c • z') x' ^ k
  have ev (r : ℝ) : (tracePoly τ p).eval r = τ (lin3 x y z r b c ^ k) := by
    simp only [tracePoly_eval, p, map_pow, atReal_linearP, lin3, add_comm _ (r • x), add_assoc]
  have ev' (r : ℝ) : (tracePoly σ q).eval r = σ (lin3 x' y' z' r b c ^ k) := by
    simp only [tracePoly_eval, q, map_pow, atReal_linearP, lin3, add_comm _ (r • x'), add_assoc]
  have he := (tracePoly τ p).eq_of_infinite_eval_eq (tracePoly σ q) ((Set.Ioi_infinite (0:ℝ)).mono
    (fun r hr => (ev r).trans ((positive r b c hr).trans (ev' r).symm)))
  rw [← ev, ← ev', he]

/-- The six coefficients of the symmetric second moment on a three-dimensional
pencil. Noncommutative multiplication is rearranged only under the trace. -/
private theorem lin3_square (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ a b, τ (a*b) = τ (b*a))
    (x y z : A) (a b c : ℝ) :
    τ ((lin3 x y z a b c)^2) = a^2 * τ (x*x) + b^2 * τ (y*y) + c^2 * τ (z*z) +
      2*a*b * τ (x*y) + 2*a*c * τ (x*z) + 2*b*c * τ (y*z) := by
  simp only [lin3, sq, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
    smul_eq_mul, hτ y x, hτ z x, hτ z y]
  ring

/-- Resolving the single missing second moment. The lower bound on the outer
pair comes from positivity at the two outer poles; the bound on `y` comes from
convex order in the tangent direction at zero. -/
theorem three_pole_second_moments (τ : A →ₗ[ℝ] ℝ) (σ : B →ₗ[ℝ] ℝ)
    (hτ : ∀ a b, τ (a*b) = τ (b*a)) (hσ : ∀ a b, σ (a*b) = σ (b*a))
    (x y z : A) (x' y' z' : B)
    (hcurve : ∀ t : ℝ, τ ((curve x y z t)^2) = σ ((curve x' y' z' t)^2))
    (hder : τ (y*y) ≤ σ (y'*y'))
    (hout : τ (curve x y z (-1) * curve x y z 1) ≤ σ (curve x' y' z' (-1) * curve x' y' z' 1))
    (a b c : ℝ) : τ ((lin3 x y z a b c)^2) = σ ((lin3 x' y' z' a b c)^2) := by
  simp only [curve, lin3_square τ hτ, lin3_square σ hσ] at hcurve
  have Ha := hcurve (-2); have Hb := hcurve (-1); have Hc := hcurve 0
  have Hd := hcurve 1; have He := hcurve 2
  norm_num at Ha Hb Hc Hd He
  simp only [curve, lin3, one_smul, neg_one_smul, neg_one_sq, one_pow, mul_add, add_mul,
    neg_mul, map_add, map_neg, hτ y x, hτ z x, hτ z y, hσ y' x', hσ z' x', hσ z' y'] at hout
  have e₀ : τ (x*x) = σ (x'*x') := by linarith
  have e₁ : τ (y*y) = σ (y'*y') := by linarith
  have e₂ : τ (z*z) = σ (z'*z') := by linarith
  have e₃ : τ (x*y) = σ (x'*y') := by linarith
  have e₄ : τ (x*z) = σ (x'*z') := by linarith
  have e₅ : τ (y*z) = σ (y'*z') := by linarith
  simp only [lin3_square τ hτ, lin3_square σ hσ, e₀, e₁, e₂, e₃, e₄, e₅]

end SynchronousBinary.Six
