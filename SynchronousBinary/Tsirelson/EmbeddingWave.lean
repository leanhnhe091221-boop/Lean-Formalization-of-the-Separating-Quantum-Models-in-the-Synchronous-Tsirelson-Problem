import SynchronousBinary.Tsirelson.EmbeddingCusp
import SynchronousBinary.Tsirelson.CornerPhaseWave

/-! §12.2. Quantitative form of the limiting corners formula (12.5). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Response.Blocks
open MatrixAnalysis
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {d k : ℕ}

/-- Sum the scalar corner errors using only the total quadratic mass. -/
theorem accumulate (u : ℝ) (w z r e : Fin d → ℝ) (c t : ℝ)
    (hnd : |u - ∑ i, w i| ≤ c * t^2)
    (hdiag : ∀ i, |(w i - z i) / t^2 + r i| ≤ e i)
    (ht : 0 < t) :
    |(u - ∑ i, z i)/t^2 + ∑ i, r i| ≤ c + ∑ i, e i := by
  have hd := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => hdiag i)
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib] at hd
  have hn : |(u - ∑ i, w i)/t^2| ≤ c := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos ht), div_le_iff₀ (sq_pos_of_pos ht)]
    exact hnd
  rw [show (u - ∑ i, z i)/t^2 + ∑ i, r i =
    (u - ∑ i, w i)/t^2 + (((∑ i, w i) - ∑ i, z i)/t^2 + ∑ i, r i) by ring]
  exact (abs_add_le _ _).trans (add_le_add hn hd)

theorem eliminate_scaled (hd : 0 < d) (μ : Fin d → ℝ) (hi : Function.Injective μ)
    (hm : ∀ j, μ j ∈ Set.Icc (0:ℝ) 4)
    (X : CMatrix (d*k)) (hx : IsSelfAdjoint X) {V : ℝ} (hv : hsNorm X ≤ V)
    {L : ℝ} (hL : 0 ≤ L) (hg : ∀ i j, i ≠ j → |(μ i - μ j)⁻¹| ≤ L)
    (f : ℝ → ℝ) (hf : Continuous f) {t : ℝ} (ht : 0 < t)
    (hlip : ∀ x y, |f x - f y| ≤ 3*t * |x-y|) :
    |(d:ℝ) * (normalizedTrace (cfc f (anchor k μ + t • X))).re -
      ∑ i, (normalizedTrace (cfc f (μ i • (1 : CMatrix k) + t • block X i))).re| ≤
      d * (3*t * ((16 * L^2 + 2 * L) * V^2)) * t^2 := by
  have h := eliminate hd μ hi (t • X) ((IsSelfAdjoint.all _).smul hx) hL hg f hf
    (by positivity : 0 ≤ 3*t) hlip
  have hsm : hsNorm (t • X) = t * hsNorm X := by
    rw [← Complex.coe_smul,hsNorm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  rw [hsm, mul_pow] at h
  refine h.trans ?_
  have hx' := anchor_bound k μ hm
  have hn := hsNorm_nonneg X
  calc
    _ ≤ d * (3*t * ((4 * 4 * L^2 + 2 * L) * (t^2 * V^2))) := by gcongr
    _ = _ := by ring

open Threshold Filter Topology

def totalError (ρ : Fin d → ℝ) (L V κ δ η : ℝ) : ℝ :=
  d * (3*(κ*δ) * ((16 * L^2 + 2 * L) * V^2)) +
    ∑ i, waveError (ρ i) κ δ η * (1 + d * V^2)

theorem totalError_tendsto {ι : Type*} {l : Filter ι} (ρ : Fin d → ℝ)
    (L V : ℝ) {κ δ η : ι → ℝ} (hk : Tendsto κ l (𝓝 0))
    (hd : Tendsto δ l (𝓝 0)) (he : Tendsto η l (𝓝 0)) :
    Tendsto (fun i => totalError ρ L V (κ i) (δ i) (η i)) l (𝓝 0) := by
  unfold totalError
  have h := (((hk.mul hd).const_mul 3).mul_const ((16 * L^2 + 2 * L) * V^2)).const_mul (d:ℝ)
  simpa using h.add (tendsto_finsetSum Finset.univ (fun i _ =>
    (waveError_tendsto (ρ i) hk hd he).mul_const (1 + d * V^2)))

/-- Formula (12.5) for actual finite matrices. The error is explicit
and uniform over the auxiliary dimension k. -/
theorem matrix_corner [NeZero k] (hd : 0 < d) (s ρ : Fin d → ℝ) (hi : Function.Injective s)
    (hs : ∀ j, s j ∈ Set.Icc (0:ℝ) 4) {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ i j, i ≠ j → |(s i - s j)⁻¹| ≤ L)
    {U μ β κ δ η : ℝ} (hm : μ ∈ Set.Icc (0:ℝ) 1) (hb : β ∈ Set.Ioc (0:ℝ) (1/32))
    (hk : 0 < κ) (hδ : δ ∈ Set.Ioc (0:ℝ) 1)
    (hp : ∀ i, ∃ n : ℤ, |invCurve U μ β (s i) / δ - n - κ / rad μ β (s i) * ρ i| ≤ κ*η)
    (X : CMatrix (d*k)) (hx : IsSelfAdjoint X) {V : ℝ} (hv : hsNorm X ≤ V)
    (hl : 0 ≤ anchor k s + (κ*δ) • X)
    (hu : anchor k s + (κ*δ) • X ≤ (4 : ℝ) • (1 : CMatrix (d*k))) :
    let f := clippedWave U μ β κ δ
    |(d:ℝ) * (normalizedTrace (cfc f (anchor k s + (κ*δ) • X)) -
        normalizedTrace (cfc f (anchor k s))).re / (κ*δ)^2 +
        ∑ j, ((normalizedTrace (cfc (fun x : ℝ => |x|) (block X j + ρ j • (1 : CMatrix k)))).re -
          |ρ j|)/2| ≤ totalError ρ L V κ δ η := by
  let f := clippedWave U μ β κ δ
  have hf : Continuous f := clippedWave_continuous U hm hb hk hδ
  have ht := mul_pos hk hδ.1
  have hn := eliminate_scaled hd s hi hs X hx hv hL hg f hf ht
    (clippedWave_lipschitz hm hb hk hδ)
  dsimp only
  rw [Complex.sub_re,mul_sub,anchor_value hd s f hf]
  unfold totalError
  refine accumulate _ _ _ _ _ _ _ hn (fun i => ?_) ht
  apply (block_error (block X i) (block_sa X hx i) (s i) (κ*δ) (ρ i)
    (waveError (ρ i) κ δ η) f hf (fun x hx' =>
      clippedWave_corner hm hb hk hδ (hs i) (block_range s _ X hx hl hu i hx') (hp i))).trans
  have he : 0 ≤ waveError (ρ i) κ δ η := by
    obtain ⟨n,hn'⟩ := hp i
    have hη := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hn') hk
    have hh := hδ.1
    unfold waveError
    positivity
  apply mul_le_mul_of_nonneg_left _ he
  apply add_le_add_right
  exact (Finset.single_le_sum (f := fun j => hsNorm (block X j)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans ((block_energy hd X).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hsNorm_nonneg _) hv 2) (Nat.cast_nonneg _)))

end SynchronousBinary.Tsirelson.Response.Blocks
