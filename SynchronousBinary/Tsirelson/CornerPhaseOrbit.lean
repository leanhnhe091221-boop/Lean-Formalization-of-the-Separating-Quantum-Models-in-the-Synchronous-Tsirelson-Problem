import SynchronousBinary.UnitaryPerturbationTaylor
import SynchronousBinary.TracialBoundedSequences

/-! The second-order conjugation error in duality with any contraction.
Both factors in the remainder have small trace two-norm. The bound is
independent of the operator norms of the generator and the perturbation. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open TracialUltrapower TracialGNS UnitaryConjugation NormedSpace
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : A →ₚ[ℂ] ℂ) (cyc : ∀ a b, τ (a*b) = τ (b*a))

include cyc

theorem trace_pair_bound (a b : A) : ‖τ (a*b)‖ ≤ ‖τ.toPreGNS a‖ * ‖τ.toPreGNS b‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (τ.toPreGNS (star a)) (τ.toPreGNS b)
  simpa only [PositiveLinearMap.preGNS_inner_def,PositiveLinearMap.ofPreGNS_toPreGNS,
    star_star,preGNS_norm_star τ cyc] using h

private theorem commutator_pair_bound (a b R : A) (hR : ‖R‖ ≤ 1) :
    ‖τ ((a*b-b*a)*R)‖ ≤ 2 * ‖τ.toPreGNS a‖ * ‖τ.toPreGNS b‖ := by
  have h (x y : A) : ‖τ (x*y*R)‖ ≤ ‖τ.toPreGNS x‖ * ‖τ.toPreGNS y‖ := by
    rw [mul_assoc]
    exact (trace_pair_bound τ cyc x _).trans (mul_le_mul_of_nonneg_left
      ((preGNS_norm_mul_right τ cyc R y).trans (mul_le_of_le_one_left (norm_nonneg _) hR))
      (norm_nonneg _))
  rw [sub_mul,map_sub]
  exact (norm_sub_le _ _).trans ((add_le_add (h a b) (h b a)).trans_eq (by ring))

theorem commutator_two_bound (K H : A) :
    ‖τ.toPreGNS (K*H-H*K)‖ ≤ 2 * ‖H‖ * ‖τ.toPreGNS K‖ := by
  rw [map_sub]
  exact (norm_sub_le _ _).trans ((add_le_add (preGNS_norm_mul_right τ cyc H K)
    (traceTwoNorm_mul_left τ H K)).trans_eq (by ring))

theorem orbit_commutator_bound (K X R : A) (hK : star K = -K) (hR : ‖R‖ ≤ 1) (s : ℝ) :
    ‖τ (orbit K (K*X-X*K) s * R)‖ ≤ 2 * ‖τ.toPreGNS K‖ * ‖τ.toPreGNS X‖ := by
  have h : star (-K) = -(-K) := by rw [star_neg,hK]
  have hR' : ‖orbit (-K) R s‖ ≤ 1 := by rw [orbit_norm _ _ h]; exact hR
  have eq (a : A) : τ (orbit K a s * R) = τ (a * orbit (-K) R s) := by
    simp only [orbit,neg_neg,mul_assoc]
    rw [cyc (exp (s • K))]
    simp only [mul_assoc]
  rw [eq]
  exact commutator_pair_bound τ cyc _ _ _ hR'

theorem exponential_pair_remainder (H Z K R : A) (hK : star K = -K) (hR : ‖R‖ ≤ 1) :
    ‖τ ((orbit K (H+Z) 1 - (H+Z+(K*H-H*K)))*R)‖ ≤
      4 * ‖H‖ * ‖τ.toPreGNS K‖^2 + 2 * ‖τ.toPreGNS K‖ * ‖τ.toPreGNS Z‖ := by
  let tr : A →L[ℝ] ℂ := ⟨τ.toLinearMap.restrictScalars ℝ,map_continuous τ⟩
  let g := fun (a : A) (s : ℝ) => τ (orbit K a s * R)
  have dg (a : A) (s : ℝ) : HasDerivAt (g a) (g (K*a-a*K) s) s :=
    tr.hasFDerivAt.comp_hasDerivAt s ((orbit_derivative K a s).mul_const R)
  have b (s : ℝ) : ‖g (K*(K*H-H*K)-(K*H-H*K)*K) s‖ ≤ 4 * ‖H‖ * ‖τ.toPreGNS K‖^2 := by
    apply (orbit_commutator_bound τ cyc K (K*H-H*K) R hK hR s).trans
    apply (mul_le_mul_of_nonneg_left (commutator_two_bound τ cyc K H) (by positivity :
      0 ≤ 2 * ‖τ.toPreGNS K‖)).trans_eq
    ring
  have a := UniformTaylor.first_order (g H) (g (K*H-H*K)) _
    (4 * ‖H‖ * ‖τ.toPreGNS K‖^2) (by positivity) (dg H) (dg _) b 1
  have c := UniformTaylor.norm_sub_le (g Z) (g (K*Z-Z*K)) 1
    (2 * ‖τ.toPreGNS K‖ * ‖τ.toPreGNS Z‖) (dg Z)
    (fun s _ => orbit_commutator_bound τ cyc K Z R hK hR s)
  simp only [g,orbit_zero,one_smul,abs_one,one_pow,mul_one] at a c
  have he : orbit K (H+Z) 1 - (H+Z+(K*H-H*K)) =
      (orbit K H 1 - H - (K*H-H*K)) + (orbit K Z 1 - Z) := by
    rw [orbit_add]
    abel
  rw [he,add_mul,map_add]
  simp only [sub_mul,map_sub] at a ⊢
  exact (norm_add_le _ _).trans (add_le_add a c)

end SynchronousBinary.Tsirelson.Response
