import SynchronousBinary.Tsirelson.EmbeddingTracial
import SynchronousBinary.Tsirelson.CornerPhaseTracial

/-! §12.2. Diagonal blocks of a tracial amplification. The same
commutator elimination works for arbitrary auxiliary von Neumann algebras. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Response.Blocks
open MatrixAnalysis
open scoped ComplexOrder CStarAlgebra
variable {d : ℕ} {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (θ : A →ₚ[ℂ] ℂ) (τ : B →ₚ[ℂ] ℂ)
    (p : B ≃⋆ₐ[ℂ] Matrix (Fin d) (Fin d) A)
    (hdec : ∀ x, (d:ℝ) * (τ x).re = ∑ i, (θ (p x i i)).re)

variable (hθ : θ 1 = 1) (cyc : ∀ x y, τ (x*y) = τ (y*x)) (hτ : τ 1 = 1)
include hdec

include hθ in
omit [StarOrderedRing A] [StarOrderedRing B] in
theorem tracial_anchor (s : Fin d → ℝ) (H : B)
    (he : p H = Matrix.diagonal (fun i => s i • (1 : A)))
    (f : ℝ → ℝ) (hf : Continuous f) :
    (d:ℝ) * (τ (cfc f H)).re = ∑ i, f (s i) := by
  rw [anchor_repr p H s he,diagonal_cfc θ τ p hdec _
    (fun _ => (IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)) f hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : IsSelfAdjoint (0 : A) := IsSelfAdjoint.zero _
  have h := cfc_comp f (fun _ : ℝ => s i) (0 : A) hx hf.continuousOn
  rw [cfc_const (s i) _ hx,Algebra.algebraMap_eq_smul_one] at h
  rw [← h]
  change (θ (cfc (fun _ : ℝ => f (s i)) (0 : A))).re = _
  rw [cfc_const _ _ hx,Algebra.algebraMap_eq_smul_one,← Complex.coe_smul,map_smul,hθ,
    smul_eq_mul,mul_one,Complex.ofReal_re]

include cyc hτ in
theorem tracial_eliminate (hd : 0 < d) (s : Fin d → ℝ) (hi : Function.Injective s)
    (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 4)
    (H X : B) (he : p H = Matrix.diagonal (fun i => s i • (1 : A)))
    (hx : IsSelfAdjoint X) {V : ℝ} (hv : ‖τ.toPreGNS X‖ ≤ V)
    {L : ℝ} (hL : 0 ≤ L) (hg : ∀ i j, i ≠ j → |(s i - s j)⁻¹| ≤ L)
    (f : ℝ → ℝ) (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (hlip : ∀ x y, |f x - f y| ≤ 3*t * |x-y|) :
    |(d:ℝ) * (τ (cfc f (H + t • X))).re -
      ∑ i, (θ (cfc f (s i • (1 : A) + t • p X i i))).re| ≤
      d * (3*t * ((16 * L^2 + 2 * L) * V^2)) * t^2 := by
  let Z := t • X
  have hz : IsSelfAdjoint Z := (IsSelfAdjoint.all _).smul hx
  have hH : IsSelfAdjoint H := by
    rw [anchor_repr p H s he]
    apply IsSelfAdjoint.map
    exact funext fun _ => ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)).star_eq
  have h := tracial_first_order τ cyc hτ H Z (skewAmplified p s Z)
    hH hz (skewAmplified_star p s Z hz) f (3*t) (by positivity) hlip
  have hsum : H + Z + (skewAmplified p s Z * H - H * skewAmplified p s Z) =
      diagonal p (fun i => s i • (1 : A) + t • p X i i) := by
    rw [add_assoc,skewAmplified_cancel p s hi H Z he,anchor_repr p H s he]
    have he' (i : Fin d) : p Z i i = t • p X i i := by
      rw [show Z = t • X from rfl,← Complex.coe_smul,map_smul,Matrix.smul_apply,Complex.coe_smul]
    simp only [he']
    exact (map_add (diagonal p) (fun i => s i • (1 : A)) (fun i => t • p X i i)).symm
  rw [hsum] at h
  rw [← diagonal_cfc θ τ p hdec (fun i => s i • (1 : A) + t • p X i i)
      (fun i => ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)).add
        ((IsSelfAdjoint.all _).smul (diag_sa p hx i))) f hf,← mul_sub,abs_mul,Nat.abs_cast]
  have hK := skewAmplified_bound θ τ p hdec hd s Z hL hg
  have hz' : ‖τ.toPreGNS Z‖ ≤ t * V := by
    rw [show Z = t • X from rfl,← Complex.coe_smul,map_smul,norm_smul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left hv ht.le
  have hK' := hK.trans (mul_le_mul_of_nonneg_left hz' hL)
  have hh := anchor_repr_bound p H s hs he
  have hv' := (norm_nonneg _).trans hv
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
  calc
    _ ≤ d * (3*t * (4 * 4 * (L * (t * V))^2 + 2 * (L * (t*V)) * (t*V))) := by gcongr
    _ = _ := by ring

open Threshold

include hθ cyc hτ in
theorem tracial_corner (hd : 0 < d) (s ρ : Fin d → ℝ) (hi : Function.Injective s)
    (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 4) {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ i j, i ≠ j → |(s i - s j)⁻¹| ≤ L)
    {U μ β κ δ η : ℝ} (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) (1/32))
    (hk : 0 < κ) (hδ : δ ∈ Set.Ioc (0:ℝ) 1)
    (hp : ∀ i, ∃ n : ℤ, |invCurve U μ β (s i) / δ - n - κ / rad μ β (s i) * ρ i| ≤ κ*η)
    (H X : B) (he : p H = Matrix.diagonal (fun i => s i • (1 : A)))
    (hx : IsSelfAdjoint X) {V : ℝ} (hv : ‖τ.toPreGNS X‖ ≤ V)
    (hl : 0 ≤ H + (κ*δ) • X)
    (hu : H + (κ*δ) • X ≤ (4 : ℝ) • (1 : B)) :
    let f := clippedWave U μ β κ δ
    |(d:ℝ) * (τ (cfc f (H + (κ*δ) • X)) - τ (cfc f H)).re / (κ*δ)^2 +
      ∑ j, ((θ (cfc (fun x : ℝ => |x|) (p X j j + ρ j • (1 : A)))).re - |ρ j|)/2| ≤
      totalError ρ L V κ δ η := by
  let f := clippedWave U μ β κ δ
  have hf : Continuous f := clippedWave_continuous U hm hb hk hδ
  have ht := mul_pos hk hδ.1
  have hn := tracial_eliminate θ τ p hdec cyc hτ hd s hi hs H X he hx hv hL hg f hf ht
    (clippedWave_lipschitz hm hb hk hδ)
  dsimp only
  rw [Complex.sub_re,mul_sub,tracial_anchor θ τ p hdec hθ s H he f hf]
  unfold totalError
  refine accumulate _ _ _ _ _ _ _ hn (fun i => ?_) ht
  apply (tracial_clippedWave_corner θ hθ (p X i i) (diag_sa p hx i)
    hm hb hk hδ (hs i) (diag_range p s _ H X he hl hu i) (hp i)).trans
  have herr : 0 ≤ waveError (ρ i) κ δ η := by
    obtain ⟨n,hn'⟩ := hp i
    have hη := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hn') hk
    have hh := hδ.1
    unfold waveError
    positivity
  apply mul_le_mul_of_nonneg_left _ herr
  apply add_le_add_right
  exact (diag_bound θ τ p hdec X i).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (Nat.cast_nonneg _))

end SynchronousBinary.Tsirelson.Response.Blocks
