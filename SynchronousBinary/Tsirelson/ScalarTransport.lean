import SynchronousBinary.Tsirelson.ScalarPrice

/-! ## Pure powers carry transfer from a face to a projection problem -/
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


lemma single_score [DecidableEq J] (N T : Model)
    (φ : Matrix J J N.A →⋆ₐ[ℂ] T.A)
    (tr : ∀ X, (Fintype.card J : ℂ) * T.τ (φ X) = ∑ i, N.τ (X i i))
    (o : J) (a : T.A) (P : Matrix I I N.A) (Q : Matrix I I T.A)
    (eq : ∀ i j, Q i j = φ (Matrix.single o o (P i j)))
    {η : ℝ} (hp : (∑ i, P i i) = η • (1:N.A)) (hq : (∑ i, Q i i) = η • a)
    (pos : 0 < η)
    (M R : I → I → ℝ) (f : I → ℝ) :
    blockScore ((T.real a)⁻¹ • T.real) Q M R f = blockScore N.real P M R f := by
  have val (b : N.A) :
      Fintype.card J * T.real (φ (Matrix.single o o b)) = N.real b := by
    simpa [Matrix.single,apply_ite] using congrArg Complex.re (tr (Matrix.single o o b))
  have mass : (T.real a)⁻¹ = Fintype.card J := by
    have h : Fintype.card J * T.real (∑ i, Q i i) = N.real (∑ i, P i i) := by
      simp only [map_sum,mul_sum,eq,val]
    rw [hp,hq,map_smul,map_smul,smul_eq_mul,smul_eq_mul,N.one,mul_left_comm] at h
    exact (eq_inv_of_mul_eq_one_left (mul_left_cancel₀ pos.ne' h)).symm
  simp only [blockScore,LinearMap.smul_apply,smul_eq_mul,mass,eq,← map_mul,
    Matrix.single_mul_single_same,val]

namespace Pure
variable {c : I → ℝ} {H η r : ℝ} [Fintype (Lower c H)] [Fintype (TopWord c H)]
variable [DecidableEq I]

theorem transport (amp : HasAmplifications C) (hc : ∀ i, 0 < c i) (hH : 0 < H)
    (hη : 0 < η) (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r)
    (p : I → ℕ) (top : ∀ i, p i ≠ 0 → (p i : ℝ) * c i = H)
    (only : ∀ w, cost c w = H → ∃ i, w = List.replicate (p i) i)
    (e : J ≃ {i : I // p i ≠ 0}) (M R : I → I → ℝ) (diag : ∀ i, R i i = 0)
    (face : FaceTransfer C c H η r M R {i | p i ≠ 0}) :
    Transfer C η (fun i j => replaceDiag (fun k => p k * M k k) M (e i).val (e j).val)
      (fun i j => offDiag R (e i).val (e j).val) := by
  intro N hn P hp ℓ
  obtain ⟨E,hE⟩ := power_equiv p top only e hH
  let A := fun i j => replaceDiag (fun k => p k * M k k) M (e i).val (e j).val
  let B := fun i j => offDiag R (e i).val (e j).val
  obtain ⟨T,F,φ,t,he,tr,eq⟩ := model_frame amp hn hc hH hη (Matrix.reindex E E P)
    (reindex_projection E P hp.1 _ hp.2)
  obtain ⟨D,G,te,le⟩ := transfer_power p top only e t F he hr rp M R diag face ℓ
  have col {X : Type} [Ring X] [StarRing X] [Algebra ℝ X] (L : Frame c H η X) :
      blocks (restrictColumn p e (powerColumn L p)) = Matrix.reindex E.symm E.symm L.Q := by
    apply Matrix.ext
    intro i j
    rw [blocks,subcolumn p e L E hE,subcolumn p e L E hE]
    rfl
  rw [col G,col F] at le
  have h (i j) : Matrix.reindex E.symm E.symm F.Q i j =
      φ (Matrix.single (rootNode c hH) (rootNode c hH) (P i j)) := by
    change F.Q (E i) (E j) = _
    rw [eq,Matrix.reindex_apply,Matrix.submatrix_apply,E.symm_apply_apply,E.symm_apply_apply]
  have score := single_score N T φ tr _ F.e P _ h hp.2
    (reindex_projection E.symm F.Q F.Q_projection _ F.Q_trace).2 hη A B ℓ
  obtain ⟨q,s⟩ := reindex_projection E.symm G.Q G.Q_projection _ G.Q_trace
  obtain ⟨D',Q,hQ,eqQ⟩ := matrix_score_corner D G.e G.ep (te.symm ▸ rp) _ q
    (fun i j => G.Q_corner (E i) (E j)) s A B ℓ
  exact ⟨D',Q,hQ,eqQ.trans_le (le.trans_eq score)⟩

end Pure
end SynchronousBinary.Tsirelson.ScalarTrace
