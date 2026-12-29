import SynchronousBinary.Tsirelson.CornerPhaseTracial

/-! §12.2. Trace-norm version of the Lipschitz inequality used before
(12.5), for a normalized tracial positive map on any C*-algebra. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open SmoothTrace TracialGNS
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
include cyc

theorem tracial_contraction {X R : A} (hx : IsSelfAdjoint X) (hr : ‖R‖ ≤ 1) :
    ‖τ (X*R)‖ ≤ (τ (CFC.abs X)).re := by
  have hp (Y : A) (hy : 0 ≤ Y) : ‖τ (Y*R)‖ ≤ (τ Y).re := by
    obtain ⟨Z,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy
    rw [mul_assoc]
    apply (trace_pair_bound τ cyc _ _).trans
    rw [preGNS_norm_star τ cyc]
    refine (mul_le_mul_of_nonneg_left
      ((preGNS_norm_mul_right τ cyc R Z).trans (mul_le_of_le_one_left (norm_nonneg _) hr))
      (norm_nonneg _)).trans_eq ?_
    rw [←sq,gnssq]
    rfl
  rw [←CFC.posPart_add_negPart X hx,map_add,Complex.add_re]
  conv_lhs => rw [←CFC.posPart_sub_negPart X hx,sub_mul,map_sub]
  exact (norm_sub_le _ _).trans
    (add_le_add (hp _ (CFC.posPart_nonneg X)) (hp _ (CFC.negPart_nonneg X)))

theorem tracial_trace_lipschitz (h1 : τ 1 = 1) (X Y : A)
    (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    (f : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hlip : ∀ x y, |f x - f y| ≤ L * |x-y|) :
    ‖τ (cfc f X) - τ (cfc f Y)‖ ≤ L * (τ (CFC.abs (X-Y))).re := by
  have h (Z : A) : ((τ (cfc f Z)).re : ℂ) = τ (cfc f Z) :=
    Complex.conj_eq_iff_re.mp ((IsSelfAdjoint.cfc.map τ).star_eq)
  rw [←h X,←h Y,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact tracial_lipschitz_dual τ cyc h1 hx hy f L hL hlip
    (fun R hR => tracial_contraction τ cyc (hx.sub hy) hR)

end SynchronousBinary.Tsirelson.Response
