import SynchronousBinary.Tsirelson.WordPrefix
import SynchronousBinary.Tsirelson.WordEdges
import SynchronousBinary.Tsirelson.WordCorner

/-! Lemma 10.1 with the full constant and the precise cubic scale. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Level
open Finset ScalarTrace
variable {ι A : Type*} {m : ι → ℕ} {N : ℕ} {η : ℝ}
variable [Fintype ι] [DecidableEq ι] [Fintype (low m N)] [Fintype (high m N)]
variable [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (F : Frame (labelCost m N) 1 η A)
  (hN : ∀ i, 2*m i < N) (σ : A →ₗ[ℝ] ℝ)

variable (D E : Option ι → Option ι → ℝ)

def positionConst (m : ι → ℕ) (N : ℕ) (f : Option ι → ℝ) : ℝ :=
  priceConst m N f + prefixConst D m N + D none none * tailConst m

def phiAt (N : ℕ) (u : Pos m) : ℝ :=
  phi m N (D none none) (fun j => D none (some j)) (fun i j => D (some i) (some j))
    u.1 u.2.val

def positionObjective (N : ℕ) (f : Option ι → ℝ)
    (x : Pos m → ℝ) (M R : Moments (Pos m)) : ℝ :=
  (∑ u, (f (some u.1) + 2 * phiAt D N u) * x u) +
    (∑ u, ∑ v, B D u v * M u v) + ∑ u, ∑ v, Cstar (D none none) E u v * R u v

def linearMom (V : Pos m → A) (u : Pos m) := σ (X V u)
def outerMom (V : Pos m → A) (u v : Pos m) := σ (X V u * X V v)
def innerMom (V : Pos m → A) (u v : Pos m) := σ (Y V u * Y V v)


omit [DecidableEq ι] [Fintype (low m N)] [Fintype (high m N)] in
lemma position_expand (hD : ∀ a b, D a b = D b a) (f : Option ι → ℝ)
    (x : Pos m → ℝ) (M R : Moments (Pos m)) :
    positionConst D m N f + positionObjective D E N f x M R =
      (priceConst m N f + ∑ u, f (some u.1) * x u) +
      ((prefixConst D m N + 2 * (∑ u, prefixPhi D N u * x u) +
        ∑ u, ∑ v, B D u v * M u v) +
        D none none * (tailConst m + (∑ u, 2 * tri (remSteps m u.1 u.2.val) * x u) +
          ∑ u, ∑ v, (↑(min (suffix u) (suffix v)) : ℝ) * R u v)) +
      ∑ u, ∑ v, Cstar 0 E u v * R u v := by
  have hφ (u : Pos m) : phiAt D N u = prefixPhi D N u +
      D none none * tri (remSteps m u.1 u.2.val) := (phi_eq D hD N u).symm
  have hc (u v : Pos m) : Cstar (D none none) E u v =
      D none none * (min (suffix u) (suffix v) : ℕ) + Cstar 0 E u v := by
    simp [Cstar,pairCost]
  simp only [positionConst,positionObjective,hφ,hc,add_mul,mul_add,sum_add_distrib,mul_sum]
  have hu := show (∑ u : Pos m, 2 * (D none none * tri (remSteps m u.1 u.2.val)) * x u) =
      ∑ u : Pos m, D none none * (2 * tri (remSteps m u.1 u.2.val) * x u) from
    sum_congr rfl fun u _ => by ring
  rw [hu]
  simp only [mul_assoc]
  ring


omit [PartialOrder A] [StarOrderedRing A] in
theorem outer_sum :
    (∑ a, ∑ b, D a b * ∑ u : low m N, ∑ v : low m N, outer F σ a b u.val v.val) =
      (∑ a, ∑ b, D a b * ∑ p ∈ range (N+1), σ (block F a p * block F b p)) +
        D none none * (∑ u : Pos m, ∑ v : Pos m,
          ∑ p ∈ range (min (suffix u) (suffix v)), tailTerm F hN σ u v p) := by
  simp only [outer_reduce F hN σ,mul_add,sum_add_distrib]
  congr 1
  simp [Fintype.sum_option]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Full count before multiplying by the scale. -/
theorem position_count (he : σ F.e = 1) (cyc : ∀ a b, σ (a*b) = σ (b*a))
    (hD : ∀ a b, D a b = D b a) (hE : ∀ a, E a a = 0)
    (f : Option ι → ℝ) (hf : f none = 0) :
    let V := topColumn F hN
    (∑ a, f a * ∑ w : low m N, σ (F.G (a :: w.val) (a :: w.val))) +
    (∑ a, ∑ b, D a b * ∑ u : low m N, ∑ v : low m N, outer F σ a b u.val v.val) +
    (∑ a, ∑ b, E a b * ∑ u : low m N, ∑ v : low m N,
      σ (F.G (a :: u.val) (b :: v.val) * F.G (b :: v.val) (a :: u.val))) =
    positionConst D m N f +
      positionObjective D E N f (linearMom σ V) (outerMom σ V) (innerMom σ V) := by
  intro V
  rw [position_expand D E hD,price_count F hN σ he f hf,outer_sum F hN σ D,
    prefix_count F hN σ D he hD,tail_count F hN σ he cyc,inner_count F hN σ E hE cyc]
  rfl


/-- Lemma 10.1 from the actual Gram recursion. -/
theorem frame_position_score (he : σ F.e = 1) (cyc : ∀ a b, σ (a*b) = σ (b*a))
    (hD : ∀ a b, D a b = D b a) (hE : ∀ a, E a a = 0)
    (f : Option ι → ℝ) (hf : f none = 0) {r : ℝ} (hr : 0 < r) :
    let V := topColumn F hN
    cornerScore (r • σ) (F.W r) D E (fun a => r*f a) =
      r^3 * (positionConst D m N f +
        positionObjective D E N f (linearMom σ V) (outerMom σ V) (innerMom σ V)) := by
  intro V
  rw [← position_count F hN σ D E he cyc hD hE f hf]
  simp only [cornerScore,F.score_X σ cyc hr,F.score_X2 σ cyc hr,F.score_Y2 σ cyc hr,
    outer,sum_add_distrib,mul_add,mul_sum]
  simp only [show ∀ a x : ℝ, r*a*(r^2*x) = r^3*(a*x) by intros; ring,
    show ∀ a x : ℝ, a*(r^3*x) = r^3*(a*x) by intros; ring]
  ring

end SynchronousBinary.Tsirelson.Word.Level
