import SynchronousBinary.Tsirelson.HornTwice
import SynchronousBinary.Tsirelson.HornRankPolar
import SynchronousBinary.TracialSequenceTrace

/-! Two exchanges at a common mesh, with tolerances chosen in reverse order. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open MatrixAnalysis Rigid.LinearRepair Filter TracialUltrapower
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem perturb_sum {d D : ℕ} (hd : 0 < d)
    (F : Fin 3 → Partition (CMatrix d) (D+1)) (X : Fin 3 → CMatrix d)
    (h : ∀ j, ‖(F j).grid - X j‖ ≤ (1:ℝ)/D) :
    ‖(matrixTrace d).toPreGNS ((∑ j, (F j).grid) - 1)‖ ≤
      3/(D:ℝ) + hsNorm ((∑ j, X j) - 1) := by
  have : NeZero d := ⟨hd.ne'⟩
  have h1 : matrixTrace d 1 = 1 := by rw [matrixTrace_eq,normalizedTrace_one]
  rw [← matrixTrace_norm,show (∑ j, (F j).grid) - 1 =
      (∑ j, ((F j).grid - X j)) + ((∑ j, X j) - 1) by rw [Finset.sum_sub_distrib]; abel,
    map_add]
  refine le_trans (norm_add_le _ _) (add_le_add_left ?_ _)
  refine (traceTwoNorm_le _ h1 _).trans ((norm_sum_le _ _).trans ?_)
  simpa [div_eq_mul_inv] using (Finset.sum_le_sum (s := Finset.univ) fun j _ => h j)

theorem grid_of_exchange (hex : Exchange (fun A => MatrixPolar A)) : GridApprox := by
  intro η hη
  obtain ⟨ε,D₂,hε,h₂⟩ := hex η hη
  obtain ⟨ρ,D₁,hρ,h₁⟩ := hex (ε/2) (by positivity)
  have hlim : Tendsto (fun D : ℕ => (3:ℝ)/D) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop D₁,eventually_ge_atTop D₂,
    hlim.eventually (ge_mem_nhds hρ),hlim.eventually (ge_mem_nhds (half_pos hε))]
    with D hD hD₁ hD₂ hρ' hε'
  intro H _ _ _ N τ h1 ht E hE
  obtain ⟨d,hd,B,hB,hx⟩ := h₁ hD hD₁ (polar_vonNeumann N) τ h1 ht E
    ((traceTwoNorm_le _ h1 _).trans (hE.trans hρ'))
  have : NeZero d := ⟨hd.ne'⟩
  have hu : matrixTrace d 1 = 1 := by rw [matrixTrace_eq,normalizedTrace_one]
  have hc : ∀ x y, matrixTrace d (x*y) = matrixTrace d (y*x) :=
    fun x y => by rw [matrixTrace_eq,matrixTrace_eq,normalizedTrace_mul_comm]
  choose F hf hw using fun j => transpose_twice hD hd τ h1 (E j) (B j) (hB j)
  have hs := perturb_sum hd F (fun j => (B j).diag ((E j).tail τ)) hf
  obtain ⟨e,he,Y,hY,hy⟩ := h₂ hD hD₂ (polar_matrix d) (matrixTrace d) hu hc F
    (hs.trans ((add_le_add hε' hx).trans (le_of_eq (add_halves ε))))
  exact ⟨e,he,fun j => (Y j).diag ((F j).tail (matrixTrace d)),
    fun j => (Y j).diag_isSelfAdjoint _,
    fun j => (Y j).diag_norm_le_one ((F j).tail_mem _ hu),hy,
    fun j => hw j (Y j) (hY j)⟩

end SynchronousBinary.Tsirelson.Weighted.Horn
