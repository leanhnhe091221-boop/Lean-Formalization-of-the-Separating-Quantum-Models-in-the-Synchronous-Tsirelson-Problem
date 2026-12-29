import SynchronousBinary.Tsirelson.ScalarIndices

/-! ## Transferring arbitrary prices through the pure-power face -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open _root_.SynchronousBinary.Tsirelson.Word
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open Finset
set_option synthInstance.maxHeartbeats 180000
variable {I J : Type} [Fintype I] [Fintype J] {C : Model → Prop}
variable {c : I → ℝ} {H η r : ℝ}
  [Fintype (Lower c H)] [Fintype (TopWord c H)]
namespace Pure
variable (p : I → ℕ)
  (top : ∀ i, p i ≠ 0 → (p i : ℝ) * c i = H)
  (only : ∀ w, cost c w = H → ∃ i, w = List.replicate (p i) i)
  (e : J ≃ {i : I // p i ≠ 0})

variable [DecidableEq I]
include top only in
theorem transfer_power {N : Model} (hn : C N) (F : Frame c H η N.A) (he : 0 < N.real F.e)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r)
    (M R : I → I → ℝ) (diag : ∀ i, R i i = 0)
    (face : FaceTransfer C c H η r M R {i | p i ≠ 0}) (ℓ : J → ℝ) :
    let A := fun i j => replaceDiag (fun k => p k * M k k) M (e i).val (e j).val
    let B := fun i j => offDiag R (e i).val (e j).val
    ∃ (D : MatrixState flatU) (G : Frame c H η D.A), D.real G.e = r ∧
      blockScore ((D.real G.e)⁻¹ • D.real) (blocks (restrictColumn p e (powerColumn G p))) A B ℓ ≤
      blockScore ((N.real F.e)⁻¹ • N.real) (blocks (restrictColumn p e (powerColumn F p))) A B ℓ := by
  intro A B
  let P := prefixes c F.hc H p top
  let a := below c H
  let g := fun i : I => if h : p i ≠ 0 then ℓ (e.symm ⟨i,h⟩) else 0
  obtain ⟨k,hk⟩ := ell_free r rp.ne' a P M (fun _ => 0) g
  obtain ⟨f,hf,D,G,te,le⟩ := face N hn F he k
  have prices (i) : ell r a P M f (e i).val = ℓ i := by
    have hn : p (e i).val ≠ 0 := (e i).property
    have he : (P (e i).val).card ≠ 0 := (prefixes_card c F.hc H p top _).trans_ne hn
    have h := (hk _).1 he
    rw [ell,hf _ hn]
    exact h.trans (by simp [g,hn])
  let σ := (N.real F.e)⁻¹ • N.real
  let τ := (D.real G.e)⁻¹ • D.real
  have hσ : σ F.e = 1 := inv_mul_cancel₀ he.ne'
  have hτ : τ G.e = 1 := inv_mul_cancel₀ (te.trans_ne rp.ne')
  have s (x y) : σ (x*y) = σ (y*x) := by
    simp only [σ,LinearMap.smul_apply,N.cyc x y]
  have t (x y) : τ (x*y) = τ (y*x) :=
    congrArg ((D.real G.e)⁻¹ * ·) (congrArg Complex.re (D.tr x y))
  have h1 : D.real = r • τ := by
    dsimp only [τ]
    rw [te,smul_inv_smul₀ rp.ne']
  have h2 : (N.real F.p)⁻¹ • N.real = r • σ := by
    dsimp only [σ]
    rw [smul_smul,F.trace_mass _ N.cyc, mul_inv]
    have eq : (Fintype.card (Lower c H) + η)⁻¹ = r := by
      exact (eq_inv_of_mul_eq_one_left hr).symm
    rw [eq]
  rw [h1,h2,frame_score G p top only τ hτ t rp M R diag f,
    frame_score F p top only σ hσ s rp M R diag f] at le
  have le' := (mul_le_mul_iff_right₀ (pow_pos rp 3)).mp (le_of_add_le_add_left le)
  refine ⟨D,G,te,?_⟩
  change blockScore τ _ _ _ _ ≤ blockScore σ _ _ _ _
  rw [blockScore_column τ t,blockScore_column σ s]
  let M' := replaceDiag (fun k => p k * M k k) M
  let R' := offDiag R
  exact le_of_eq_of_le (indexed_score p e τ (powerColumn G p) (fun i h => if_pos h) M' R'
    (ell r a P M f) ℓ prices) (le_of_le_of_eq le' (indexed_score p e σ (powerColumn F p)
    (fun i h => if_pos h) M' R' (ell r a P M f) ℓ prices).symm)

end Pure
end SynchronousBinary.Tsirelson.ScalarTrace
