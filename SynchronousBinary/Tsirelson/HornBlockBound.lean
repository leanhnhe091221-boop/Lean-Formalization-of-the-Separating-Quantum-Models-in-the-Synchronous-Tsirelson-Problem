import SynchronousBinary.Tsirelson.HornBlockCorner

/-! Estimates for the row and column diagonal of the dilation. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn.Block
open Matrix SynchronousBinary.MatrixSpectral
open scoped ComplexOrder CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {D : ℕ} {B G : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Fintype G] [DecidableEq G] (E : Col D → B)

def diag (x : B) : RowMat B G D := diagonal fun i => panel E x i.1

theorem mean_le (hD : 0 < D) (he : ∀ q, IsStarProjection (E q)) :
    mean E ≤ (3:ℝ) • (1:B) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun q _ => (he q).le_one)
  apply (smul_le_smul_of_nonneg_left h (show 0 ≤ rate D by unfold rate; positivity)).trans
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  have h' : rate D * (Fintype.card (Col D) : ℝ) = 3 := by
    simp only [rate,Col,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  rw [h']

theorem diag_proj_le (he : ∀ q, IsStarProjection (E q)) :
    rep (diag (G := G) E 1) ≤ 1 := by
  have h := diag_mono (I := Site D × G) (fun i => show panel E 1 i.1 ≤ 1 by
    rcases i with ⟨i|i,g⟩
    · exact le_rfl
    · exact (he i).le_one)
  rw [diagonal_one,map_one] at h
  exact h

theorem diag_mean_le (hD : 0 < D) (he : ∀ q, IsStarProjection (E q)) :
    rep (diag (G := G) E (mean E)) ≤ (3:ℝ) • (1 : CStarMatrix _ _ _) := by
  have h1 : (1:B) ≤ (3:ℝ) • (1:B) := by
    simpa only [one_smul] using
      smul_le_smul_of_nonneg_right (by norm_num : (1:ℝ) ≤ 3) (show (0:B) ≤ 1 from zero_le_one)
  have h := diag_mono (I := Site D × G) (fun i =>
    show panel E (mean E) i.1 ≤ (3:ℝ) • (1:B) by
      rcases i with ⟨i|i,g⟩
      · exact mean_le E hD he
      · exact (he i).le_one.trans h1)
  have hd : (fun _ : Site D × G => (3:ℝ) • (1:B)) = (3:ℝ) • (fun _ => (1:B)) := rfl
  rw [hd,diagonal_smul,diagonal_one,rep_real,map_one] at h
  exact h

theorem diag_error [Nonempty G] (τ : B →ₚ[ℂ] ℂ) (hD : 0 < D) (x : B) :
    ‖(amp τ).toPreGNS (rep (diag (G := G) E x) - rep (diag E 1))‖ ≤
      ‖τ.toPreGNS (x-1)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← map_sub,diag,diag,diagonal_sub,diag_square]
  have hp : (0:ℝ) < Fintype.card G := by positivity
  have hq : (0:ℝ) < D := by positivity
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,panel,Sum.elim_inl,Sum.elim_inr,
    sub_self,map_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Site,Col,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat]
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [show 0 ≤ (D:ℝ) * Fintype.card G * ‖τ.toPreGNS (x-1)‖ ^ 2 by positivity]

end SynchronousBinary.Tsirelson.Weighted.Horn.Block
