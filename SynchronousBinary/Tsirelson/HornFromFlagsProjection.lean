import SynchronousBinary.Tsirelson.HornFromFlagsChain
import SynchronousBinary.Tsirelson.HornFromFlagsMatrix

/-! Put a transformed flag into an orthonormal basis, keeping both the
multiplicities of the new grid and the trace of the squared discrepancy. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open MatrixAnalysis Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {D d m : ℕ}

lemma trace_star_projection (W : Submodule ℂ H) :
    LinearMap.trace ℂ H W.starProjection.toLinearMap = (Module.finrank ℂ W : ℂ) := by
  have hp : LinearMap.IsProj W W.starProjection.toLinearMap :=
    ⟨W.starProjection_apply_mem,fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  exact hp.trace

theorem equidistant_image (Φ : (H →L[ℂ] H) →⋆ₐ[ℝ] CMatrix d)
    (hΦ : ∀ x, Matrix.trace (Φ x) = LinearMap.trace ℂ H x.toLinearMap)
    (hd : d = D*m) (hm : 0 < m) (hD : 0 < D) (hd' : d = Module.finrank ℂ H)
    (V : ℕ → Submodule ℂ H) (hv : Monotone V)
    (hv' : ∀ p, p ≤ D → Module.finrank ℂ (V p) = p * m) (g : H ≃ₗ[ℂ] H) :
    Equidistant D d (fun p => Φ ((V p).map g.toLinearMap).starProjection) := by
  let U := fun p => (V p).map g.toLinearMap
  have he (p) (hp : p ≤ D) : Module.finrank ℂ (U p) = p*m :=
    (g.finrank_map_eq (V p)).trans (hv' p hp)
  have hz : U 0 = ⊥ := Submodule.finrank_eq_zero.mp ((he _ (Nat.zero_le _)).trans (zero_mul _))
  have ht : U D = ⊤ := Submodule.eq_top_of_finrank_eq ((he _ le_rfl).trans (hd.symm.trans hd'))
  change Equidistant D d (fun p => Φ (U p).starProjection)
  constructor
  · exact (congrArg (fun W : Submodule ℂ H => Φ W.starProjection) hz).trans (by rw [Submodule.starProjection_bot,map_zero])
  · exact (congrArg (fun W : Submodule ℂ H => Φ W.starProjection) ht).trans (by rw [Submodule.starProjection_top',map_one])
  · exact fun _ => isStarProjection_starProjection.map Φ
  · intro p q hpq
    have hu : U p ≤ U q := Submodule.map_mono (hv hpq)
    rw [←map_mul]
    exact congrArg Φ (Submodule.starProjection_comp_starProjection_of_le hu)
  · intro k hk
    rw [normalizedTrace_re,hΦ,trace_star_projection,he k hk,Complex.natCast_re,hd]
    push_cast
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hD' : (0:ℝ) < D := by exact_mod_cast hD
    field_simp

lemma hs_image_bound (Φ : (H →L[ℂ] H) →⋆ₐ[ℝ] CMatrix d)
    (hΦ : ∀ x, Matrix.trace (Φ x) = LinearMap.trace ℂ H x.toLinearMap)
    (hd : 0 < d) (R : H →L[ℂ] H) (hr : IsSelfAdjoint R) {c : ℝ}
    (ht : (LinearMap.trace ℂ H (R.toLinearMap * R.toLinearMap)).re ≤ c * d) :
    hsNorm (Φ R) ≤ Real.sqrt c := by
  have hh : (Φ R)ᴴ = Φ R := (hr.map Φ).star_eq
  rw [hsNorm_eq_sqrt_trace,hh,←map_mul,normalizedTrace_re,hΦ,ContinuousLinearMap.toLinearMap_mul]
  apply Real.sqrt_le_sqrt
  exact (div_le_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr ht

variable {A : Type} [CStarAlgebra A] [PartialOrder A]
    (τ : A →ₚ[ℂ] ℂ) (E : Fin 3 → Partition A (D+1))

def discrepancy (V : Fin 3 → ℕ → Submodule ℂ H) (g : H ≃ₗ[ℂ] H) : H →L[ℂ] H :=
  (∑ j, ∑ a, (τ ((E j).P a)).re • ((V j a.val).map g.toLinearMap).starProjection) - 1

lemma discrepancy_selfadjoint (V : Fin 3 → ℕ → Submodule ℂ H) (g : H ≃ₗ[ℂ] H) :
    IsSelfAdjoint (discrepancy τ E V g) := by
  have hs (W : Submodule ℂ H) : star W.starProjection = W.starProjection :=
    isStarProjection_starProjection.isSelfAdjoint.star_eq
  simp only [discrepancy,IsSelfAdjoint,star_sub,star_sum,star_smul,star_trivial,hs,star_one]
/-- A common change of basis with small squared trace defect gives
the requested model with exactly uniform multiplicities. -/
theorem exchange_of_discrepancy [StarOrderedRing A] (hD : 0 < D) (hm : 0 < m)
    (hdim : Module.finrank ℂ H = D * m)
    (V : Fin 3 → ℕ → Submodule ℂ H) (hv : ∀ j, Monotone (V j))
    (hv' : ∀ j p, p ≤ D → Module.finrank ℂ (V j p) = p * m)
    (g : H ≃ₗ[ℂ] H) {c : ℝ}
    (ht : let R := discrepancy τ E V g
          (LinearMap.trace ℂ H (R.toLinearMap * R.toLinearMap)).re ≤ c * Module.finrank ℂ H) :
    ∃ (d : ℕ) (_ : 0 < d) (B : Fin 3 → Partition (CMatrix d) D),
      (∀ j, Uniform (B j)) ∧
      hsNorm ((∑ j, (B j).diag ((E j).tail τ)) - 1) ≤ Real.sqrt c := by
  have hd : 0 < Module.finrank ℂ H := hdim.symm ▸ Nat.mul_pos hD hm
  let _ : Nontrivial H := Module.finrank_pos_iff.mp hd
  obtain ⟨Φ,hΦ⟩ := unitary_matrix_model H
  have hp (j) := equidistant_image Φ hΦ hdim hm hD rfl (V j) (hv j) (hv' j) g
  refine ⟨_,hd,fun j => (hp j).pieces,fun j => (hp j).uniform,?_⟩
  have he := hs_image_bound Φ hΦ hd _ (discrepancy_selfadjoint τ E V g) ht
  simp only [discrepancy,map_sub,map_sum,map_smul,map_one] at he
  have he' (j) := (hp j).diag τ (E j)
  simpa only [he'] using! he

end SynchronousBinary.Tsirelson.Weighted.Horn
