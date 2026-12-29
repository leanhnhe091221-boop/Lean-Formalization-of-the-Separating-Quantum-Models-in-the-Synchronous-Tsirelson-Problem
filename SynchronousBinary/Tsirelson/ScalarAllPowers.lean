import SynchronousBinary.Tsirelson.ScalarDual
import SynchronousBinary.Tsirelson.ScalarTransport
import SynchronousBinary.Tsirelson.Word

/-! ## Transfer along coprime pure powers -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open _root_.SynchronousBinary.Tsirelson.Word
variable {I : Type} [Fintype I] [DecidableEq I] {C : Model → Prop} {η : ℝ}

theorem Transfer.powers (corners : HasCorners C) (amp : HasAmplifications C)
    {M R : Option I → Option I → ℝ} (hM : ∀ i j, M i j = M j i) (hR : ∀ i j, R i j = R j i)
    (tr : ∀ κ : ℝ, 0 < κ → κ < 1 → Transfer C κ M R)
    (p : I → ℕ) (hp : ∀ i, 0 < p i) (cop : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (hη : 0 < η) :
    Transfer C η (replaceDiag (fun i => p i * cutX M R i i) (cutX M R)) (offDiag (cutY R)) := by
  let c := fun i => 1 / (p i : ℝ)
  have hc : ∀ i, 0 < c i := fun i => one_div_pos.mpr (by exact_mod_cast hp i)
  let : Fintype (Lower c 1) := (finite_lower_words c hc 1).fintype
  let : Finite (TopWord c 1) := finite_top_words hc 1
  let : Fintype (TopWord c 1) := Fintype.ofFinite _
  let a : ℝ := Fintype.card (Lower c 1)
  have ha : 1 ≤ a := by
    have h : 0 < Fintype.card (Lower c 1) :=
      Fintype.card_pos_iff.mpr ⟨⟨[],zero_lt_one⟩⟩
    dsimp only [a]
    exact_mod_cast Nat.succ_le_iff.mpr h
  let r := (a + η)⁻¹
  have h : 1 < a + η := by linarith
  have rp : 0 < r := inv_pos.mpr (zero_lt_one.trans h)
  have hr : r * (Fintype.card (Lower c 1) + η) = 1 :=
    inv_mul_cancel₀ (zero_lt_one.trans h).ne'
  have top (i) (_ : p i ≠ 0) : (p i : ℝ) * c i = 1 := by
    dsimp only [c]
    rw [mul_one_div,div_self (by exact_mod_cast (hp i).ne')]
  have only (w) (hw : ScalarTrace.cost c w = 1) : ∃ i, w = List.replicate (p i) i :=
    (_root_.SynchronousBinary.Tsirelson.Word.pure_powers p hp cop zero_lt_one w).mp hw
  let e : I ≃ {i // p i ≠ 0} :=
    ⟨fun i => ⟨i,(hp i).ne'⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  have tf := (tr (1-r) (sub_pos.mpr (inv_lt_one_of_one_lt₀ h)) (by linarith)).to_face
    corners hc zero_lt_one hη hr rp hM hR {i | p i ≠ 0}
  exact Pure.transport amp hc zero_lt_one hη hr rp p top only e _ _
    (fun i => by simp [cutY]) tf

end SynchronousBinary.Tsirelson.ScalarTrace
