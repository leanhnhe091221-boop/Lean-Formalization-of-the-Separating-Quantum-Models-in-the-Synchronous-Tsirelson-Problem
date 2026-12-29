import SynchronousBinary.Tsirelson.CornerPhaseLipschitz
import SynchronousBinary.Tsirelson.CornerPhaseOrbit

/-! §12.2, first step of (12.5). Exponential conjugation of H+Z removes
the off-diagonal perturbation to first order, uniformly in matrix size
and without an operator-norm bound on the velocity. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open MatrixAnalysis UnitaryConjugation NormedSpace
open Rigid.LinearRepair (matrixTrace matrixTrace_eq)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {d : ℕ}

theorem matrix_orbit_cfc (X K : CMatrix d) (hX : IsSelfAdjoint X) (hK : star K = -K)
    (f : ℝ → ℝ) (s : ℝ) : IsSelfAdjoint (orbit K X s) ∧
    normalizedTrace (cfc f (orbit K X s)) = normalizedTrace (cfc f X) := by
  let U : unitary (CMatrix d) := ⟨exp (s • K),exp_unitary K hK s⟩
  let φ := (Unitary.conjStarAlgAut ℂ (CMatrix d) U).toStarAlgHom
  have he : orbit K X s = φ X := by
    change _ = exp (s • K)*X*star (exp (s • K))
    rw [orbit,star_exp,star_smul,star_trivial,hK]
  rw [he]
  refine ⟨hX.map φ,?_⟩
  rw [← φ.map_cfc f X (X.finite_real_spectrum.continuousOn _) (map_continuous φ) hX (hX.map φ)]
  change normalizedTrace ((U : CMatrix d)*cfc f X*star (U : CMatrix d)) = _
  rw [normalizedTrace_mul_comm,← mul_assoc,Unitary.coe_star_mul_self,one_mul]

theorem matrix_trace_remainder (H Z K : CMatrix d)
    (hH : IsSelfAdjoint H) (hZ : IsSelfAdjoint Z) (hK : star K = -K) :
    (normalizedTrace (cfc (fun x : ℝ => |x|) (orbit K (H+Z) 1 - (H+Z+(K*H-H*K))))).re ≤
      4 * ‖H‖ * ‖(matrixTrace d).toPreGNS K‖^2 +
        2 * ‖(matrixTrace d).toPreGNS K‖ * ‖(matrixTrace d).toPreGNS Z‖ := by
  have hs := (matrix_orbit_cfc (H+Z) K (hH.add hZ) hK id 1).1
  have ht := (hH.add hZ).add (commutator_selfAdjoint K H hK hH)
  obtain ⟨R,hR,h⟩ := trace_norm_sign _ (hs.sub ht)
  rw [h,← matrixTrace_eq]
  apply (Complex.re_le_norm _).trans
  apply exponential_pair_remainder (matrixTrace d) _ H Z K R hK hR
  intro a b
  rw [matrixTrace_eq,matrixTrace_eq,normalizedTrace_mul_comm]

theorem matrix_trace_first_order (H Z K : CMatrix d)
    (hH : IsSelfAdjoint H) (hZ : IsSelfAdjoint Z) (hK : star K = -K)
    (f : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hlip : ∀ x y, |f x - f y| ≤ L * |x-y|) :
    |(normalizedTrace (cfc f (H+Z))).re - (normalizedTrace (cfc f (H+Z+(K*H-H*K)))).re| ≤
      L * (4 * ‖H‖ * ‖(matrixTrace d).toPreGNS K‖^2 +
        2 * ‖(matrixTrace d).toPreGNS K‖ * ‖(matrixTrace d).toPreGNS Z‖) := by
  obtain ⟨hs,e⟩ := matrix_orbit_cfc (H+Z) K (hH.add hZ) hK f 1
  rw [← e]
  exact (matrix_trace_lipschitz _ _ hs
    ((hH.add hZ).add (commutator_selfAdjoint K H hK hH)) f L hL hlip).trans
      (mul_le_mul_of_nonneg_left (matrix_trace_remainder H Z K hH hZ hK) hL)

end SynchronousBinary.Tsirelson.Response
