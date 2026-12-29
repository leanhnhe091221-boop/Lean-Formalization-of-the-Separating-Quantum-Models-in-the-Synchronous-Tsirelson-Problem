import SynchronousBinary.Tsirelson.ScalarTransport
import SynchronousBinary.Tsirelson.WordShiftDeform
import SynchronousBinary.Tsirelson.ArithmeticLine
/-! Pure-power specialization of the physical score, Proposition 9.1. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter _root_.SynchronousBinary.Tsirelson.Word
open scoped Topology
namespace Physical

open ScalarTrace
variable {I : Type} [Fintype I] [DecidableEq I]

/- Identify the selected support of the extension by zero. -/
omit [Fintype I] [DecidableEq I] in
lemma support_eight (e : Fin 8 ↪ I) (p : LengthVector) (hp : ∀ i, 0 < p i) :
    ∃ (q : I → ℕ) (f : Fin 8 ≃ {i // q i ≠ 0}),
      (∀ i, (f i).val = e i) ∧ (∀ i, q (e i) = p i) ∧ {i | q i ≠ 0} = Set.range e := by
  let q := Function.extend e p (0 : I → ℕ)
  have hq (i) : q (e i) = p i := e.injective.extend_apply _ _ _
  have he : {i | q i ≠ 0} = Set.range e := by
    ext a
    constructor
    · intro ha
      by_contra hm
      exact ha (Function.extend_apply' _ _ _ hm)
    · rintro ⟨i, rfl⟩
      exact show q (e i) ≠ 0 by rw [hq]; exact (hp i).ne'
  let f : Fin 8 → {i // q i ≠ 0} := fun i => ⟨e i, by rw [hq]; exact (hp i).ne'⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => e.injective (congrArg Subtype.val h), ?_⟩
    intro a
    obtain ⟨i,hi⟩ : a.val ∈ Set.range e := he ▸ (show a.val ∈ {i | q i ≠ 0} from a.property)
    exact ⟨i,Subtype.ext hi⟩
  exact ⟨q, Equiv.ofBijective f hf, fun _ => rfl, hq, he⟩

def eightM (K : ShiftKernel (Option I)) (e : Fin 8 ↪ I) : GapArray :=
  fun i j => cutX (shiftH (Shift.polar K)) (shiftN (Shift.polar K)) (e i) (e j)

def eightR (K : ShiftKernel (Option I)) (e : Fin 8 ↪ I) : GapArray :=
  fun i j => cutY (shiftN (Shift.polar K)) (e i) (e j)

/-- After eliminating the least eigenvalue, the diagonal of M is multiplied by
the exponents. All the entries of R retain their original scale. -/
theorem proposition_9_1_affine {c : I → ℝ} (hc : ∀ i, 0 < c i) (sep : Shift.Separated c)
    (K : ShiftKernel (Option I)) (e : Fin 8 ↪ I)
    (vary : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 → Shift.Deformation c κ K (Set.range e))
    (p : LengthVector) (hp : ∀ i, 0 < p i) {H : ℝ} (hH : 0 < H)
    (top : ∀ i, (p i : ℝ) * c (e i) = H)
    (only : ∀ w : List I, Word.cost c w = H → ∃ i, w = List.replicate (p i) (e i))
    {η : ℝ} (hη : 0 < η) :
    Transfer FaceModel η (replaceDiag (fun i => p i * eightM K e i i) (eightM K e))
      (offDiag (eightR K e)) := by
  obtain ⟨q, f, hf, hq, he⟩ := support_eight e p hp
  let : Fintype (Lower c H) := (finite_lower_words c hc H).fintype
  let : Finite (TopWord c H) := finite_top_words hc H
  let : Fintype (TopWord c H) := Fintype.ofFinite _
  let a : ℝ := Fintype.card (Lower c H)
  have ha : 1 ≤ a := by
    have h : 0 < Fintype.card (Lower c H) := Fintype.card_pos_iff.mpr ⟨⟨[],hH⟩⟩
    dsimp only [a]
    exact_mod_cast Nat.succ_le_iff.mpr h
  let r := (a + η)⁻¹
  have h : 1 < a + η := by linarith
  have rp : 0 < r := inv_pos.mpr (zero_lt_one.trans h)
  have hr : r * (Fintype.card (Lower c H) + η) = 1 :=
    inv_mul_cancel₀ (zero_lt_one.trans h).ne'

  have ht (i : I) (hi : q i ≠ 0) : (q i : ℝ) * c i = H := by
    obtain ⟨k,rfl⟩ : i ∈ Set.range e := he ▸ (show i ∈ {i | q i ≠ 0} from hi)
    rw [hq,top]
  have ho (w : List I) (hw : ScalarTrace.cost c w = H) :
      ∃ i, w = List.replicate (q i) i := by
    obtain ⟨i,rfl⟩ := only w hw
    exact ⟨e i,by rw [hq]⟩
  have hv := vary (1-r) (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ h).le) (by linarith)
  rw [← he] at hv
  have face := Shift.face_transfer_affine hc sep hH hη hr rp hv
  have tr := ScalarTrace.Pure.transport face_amplifications hc hH hη hr rp q ht ho f _ _
    (fun i => by simp [cutY]) face
  unfold eightM eightR offDiag replaceDiag
  simpa only [replaceDiag, offDiag, hf, hq, e.injective.eq_iff] using tr

theorem proposition_9_1 {c : I → ℝ} (hc : ∀ i, 0 < c i) (sep : Shift.Separated c)
    (K : ShiftKernel (Option I)) (e : Fin 8 ↪ I)
    (vary : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 → Shift.Deformation c κ K (Set.range e))
    (p : LengthVector) (hp : ∀ i, 0 < p i) {H : ℝ} (hH : 0 < H)
    (top : ∀ i, (p i : ℝ) * c (e i) = H)
    (only : ∀ w : List I, Word.cost c w = H → ∃ i, w = List.replicate (p i) (e i))
    {η : ℝ} (hη : 0 < η) :
    Transfer (Tested 5) η (replaceDiag (fun i => p i * eightM K e i i) (eightM K e))
      (offDiag (eightR K e)) :=
  fun N hn => proposition_9_1_affine hc sep K e vary p hp hH top only hη N (.inl hn)

end Physical
end SynchronousBinary.Tsirelson.Threshold
