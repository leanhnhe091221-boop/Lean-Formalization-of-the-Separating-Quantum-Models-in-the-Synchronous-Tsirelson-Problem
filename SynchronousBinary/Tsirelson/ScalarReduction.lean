import SynchronousBinary.Tsirelson.ScalarAllPowers
import SynchronousBinary.Tsirelson.ScalarCoefficients

/-! ## From the eight spectral labels to the distinguished-letter face -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open _root_.SynchronousBinary.Tsirelson.Word
namespace Reduction
variable {C : Model → Prop} (p : LengthVector) (M R : GapArray)
  (corners : HasCorners C) (amp : HasAmplifications C)
  (hM : ∀ i j, M i j = M j i) (hR : ∀ i j, R i j = R j i)
  (tr : ∀ η : ℝ, 0 < η → η < 8 →
    Transfer C η (replaceDiag (fun i => p i * M i i) M) (offDiag R))

include corners amp hM hR tr in
theorem seven_transfer (L : Fin 7 → ℕ) (hl : ∀ i, 3 ≤ L i)
    (cop : Pairwise (fun i j => Nat.Coprime (L i) (L j)))
    {κ : ℝ} (hk : 0 < κ) :
    Transfer C κ (D p M R L) (B p M R) := by
  have initial (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      Transfer C x (firstM p M) (firstR R) :=
    (tr x hx (by linarith)).reindex starEquiv
  have h := Transfer.powers corners amp (firstM_symm p M hM) (firstR_symm R hR)
    initial L (fun i => by have := hl i; omega) cop (inv_pos.mpr hk)
  have e : (fun i => (L i : ℝ) * cutX (firstM p M) (firstR R) i i) =
      (fun i => (L i : ℝ) * c p M R i) :=
    funext fun i => congrArg ((L i : ℝ) * ·) (V_diag p M R hM hR i)
  rw [e] at h
  exact (Transfer.flip corners amp 0 hk h).reindex diamondEquiv

include corners amp hM hR tr in
theorem second_transfer :
    SecondTransfer C (c p M R) (d p M R) (Threshold.Physical.d R) (Threshold.Physical.z R)
      (E p M R) := by
  intro L hl cop _ m N _ hm η r hη _ _ _ rp hr
  have hc : ∀ i, 0 < labelCost m N i := by
    rintro (_|i)
    · rw [labelCost]
      positivity
    · rw [labelCost,sub_pos,div_lt_one (by positivity)]
      have h : (m i : ℝ) < N := by exact_mod_cast (show m i < N by have := hm i; omega)
      linarith
  have hcard : 1 ≤ (Fintype.card (Lower (labelCost m N) 1) : ℝ) := by
    have h : 0 < Fintype.card (Lower (labelCost m N) 1) :=
      Fintype.card_pos_iff.mpr ⟨⟨[],zero_lt_one⟩⟩
    exact_mod_cast Nat.succ_le_iff.mpr h
  have hk : 0 < 1-r := by
    have h := mul_lt_mul_of_pos_left (show (1 : ℝ) <
      Fintype.card (Lower (labelCost m N) 1) + η by linarith) rp
    rw [hr,mul_one] at h
    exact sub_pos.mpr h
  have start := seven_transfer p M R corners amp hM hR tr L hl cop hk
  rw [← D_eq p M R L hM hR]
  exact start.to_face corners hc zero_lt_one hη hr rp (D_symm p M R L hR)
    (B_symm p M R hM) Set.univ

end Reduction
end SynchronousBinary.Tsirelson.ScalarTrace
