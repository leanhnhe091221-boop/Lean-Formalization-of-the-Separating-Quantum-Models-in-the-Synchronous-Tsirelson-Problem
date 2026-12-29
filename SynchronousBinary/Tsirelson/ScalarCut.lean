import SynchronousBinary.Tsirelson.ScalarPenalty

/-! ## Eliminating one label after taking a minimizing face -/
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
  [Fintype (Lower c H)] [Fintype (TopWord c H)] [DecidableEq I]

theorem Frame.eliminate {N : Model} (F : Frame c H η N.A)
    (σ : N.A →ₗ[ℝ] ℝ) (unit : σ F.p = 1) (cyc : ∀ a b, σ (a*b) = σ (b*a))
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r)
    (M R : Option I → Option I → ℝ) (f : Option I → ℝ)
    (hM : ∀ i j, M i j = M j i) (hR : ∀ i j, R i j = R j i) :
    blockScore σ (F.P r) M R f = balance (1-r) M R f none * (1-r) +
      cornerScore σ (F.W r) (cutX M R) (cutY R) (residual (1-r) M R f) := by
  have left : ∀ i, F.p * F.column r i = F.column r i := by
    rintro (_|i)
    · have h : F.o r * F.p = F.o r := supported_sqrt (by
        rw [sub_mul,F.pp.isIdempotentElem.eq,smul_mul_assoc,F.D_p])
      change F.p * F.o r = F.o r
      simpa only [star_mul,F.o_star,F.pp.isSelfAdjoint.star_eq] using congrArg star h
    · have h := congrArg star (F.shift_p i)
      rw [star_mul,F.pp.isSelfAdjoint.star_eq] at h
      change F.p * F.W r i = F.W r i
      rw [Frame.W,mul_smul_comm,← mul_assoc,h]
  obtain ⟨sx,sy⟩ := F.column_sums rp hr
  rw [Frame.P,blockScore_column _ cyc]
  exact corner_eliminate σ cyc (F.column r) _ _ _ unit
    (Frame.column_support _ _ F.column_initial sy) left sx sy _ _ _ hM hR

theorem Transfer.to_face {M R : Option I → Option I → ℝ}
    (tr : Transfer C (1-r) M R) (corners : HasCorners C)
    (hc : ∀ i, 0 < c i) (hH : 0 < H) (hη : 0 < η)
    (hr : r * (Fintype.card (Lower c H) + η) = 1) (rp : 0 < r)
    (hM : ∀ i j, M i j = M j i) (hR : ∀ i j, R i j = R j i) (S : Set I) :
    FaceTransfer C c H η r (cutX M R) (cutY R) S := by
  intro N hn F he ℓ
  obtain ⟨T,j,P,t,hP,cost,eq⟩ := model_lift corners hn F he hr rp
  obtain ⟨f,_,hf⟩ := residual_free (1-r) M R 0 ℓ
  obtain ⟨D,G,te,g,le⟩ := tr.face_minimum hc hH hη hr rp t P hP cost f
  let σ := (N.real F.p)⁻¹ • N.real
  have nz : N.real F.p ≠ 0 := by
    rw [F.trace_mass N.real N.cyc]
    positivity
  have unit : σ F.p = 1 := inv_mul_cancel₀ nz
  have cyc (a b) : σ (a*b) = σ (b*a) := by simp only [σ,LinearMap.smul_apply,N.cyc a b]
  have norm (x) : σ (j.incl x) = T.real x := by
    simp only [σ,LinearMap.smul_apply,smul_eq_mul,j.real_trace F.pp,inv_mul_cancel_left₀ nz]
  have h : blockScore T.real P M R f = blockScore σ (F.P r) M R f := by
    simp only [blockScore,← norm,map_mul j.incl,eq]
  have u : D.real G.p = 1 := by rw [g]; exact (ofMatrix D).one
  rw [h,F.eliminate σ unit cyc hr rp M R f hM hR,
    G.eliminate (N:=ofMatrix D) D.real u D.cyclic hr rp M R f hM hR,hf] at le
  exact ⟨ℓ,fun _ _ => rfl,D,G,te,le_of_add_le_add_left le⟩

end SynchronousBinary.Tsirelson.ScalarTrace
