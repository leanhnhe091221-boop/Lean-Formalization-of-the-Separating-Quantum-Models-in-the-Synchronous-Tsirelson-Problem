import SynchronousBinary.Tsirelson.EmbeddingOpen
import SynchronousBinary.Tsirelson.ThresholdMotion
import SynchronousBinary.Tsirelson.FactorImplications
import SynchronousBinary.Tsirelson.AppendixAAnalyticArrays

/-! Proposition 9.1 at arbitrary admissible case-I parameters.
Construct the local physical frame through a prescribed simple
orthonormal eigenbasis. The general transfer tests only E₅. -/
noncomputable section
namespace SynchronousBinary.Tsirelson
open Filter Topology _root_.SynchronousBinary.Tsirelson.Word
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ScalarTrace

theorem Transfer.tracial {I : Type} [Fintype I] {η : ℝ} {M R : I → I → ℝ}
    (h : Transfer (Tested 5) η M R) (h5 : E 5) : Transfer Tracial η M R :=
  fun N _ => h N (h5.amplificationTest N.M N.τ N.unit N.tr N.faithful N.normal)

end ScalarTrace

namespace Threshold.Physical
open Matrix Rigid AppendixA ScalarTrace
open scoped Matrix.Norms.L2Operator Classical

variable {n : ℕ} {x : GapVector} {f : Option (Fin 8) → Site n}
  {V : GapVector → Rigid.Mat n} {r : GapVector → Site n → ℝ}

def TracialEightTransfer (M R : GapArray) (p : LengthVector) : Prop :=
  ∀ η : ℝ, 0 < η → η < 8 →
    Transfer Tracial η (replaceDiag (fun i => p i * M i i) M) (offDiag R)

theorem EightTransfer.tracial {M R : GapArray} {p : LengthVector}
    (h : EightTransfer M R p) (h5 : E 5) : TracialEightTransfer M R p :=
  fun η hp hu N _ => h η hp hu N
    (.inl (h5.amplificationTest N.M N.τ N.unit N.tr N.faithful N.normal))

theorem proposition_9_1_of_E_five (h5 : E 5) (hf : Function.Injective f)
    (hr : AnalyticAt ℝ r x) (hd : Function.Injective (fderiv ℝ (selected r f) x))
    (hb : ∀ᶠ y in 𝓝 x, FrameAt r V y) (hs : AppendixA.Separated (r x))
    (ho : StrictLeast (r x) (f none)) {H : ℝ} (hH : 0 < H) (p : LengthVector)
    (hw : ∀ w : List (Labels f), Word.cost (allGaps r f x) w = H ↔
      ∃ i, w = List.replicate (p i) (.inl i)) :
    TracialEightTransfer (arrayM (physicalWeights n) V f x) (arrayR (physicalWeights n) V f x) p :=
  (proposition_9_1_physical hf hr hd hb hs ho hH p hw).tracial h5

theorem atField_symmetric (n : ℕ) (x : GapVector) : (atField n x).IsSymm := by
  have e : atField n x = physicalK (physicalWeights n x) (pad8 x) :=
    (physicalWeights n x).field_appendix (pad8 x)
  rw [e]
  exact isHermitian_iff_isSymm.mp (physicalK_hermitian _ _)

theorem atField_analytic (ha : AdmissibleAt n x) : AnalyticAt ℝ (atField n) x := by
  have e : atField n = (fun y => physicalK (physicalWeights n y) (pad8 y)) :=
    funext fun y => (physicalWeights n y).field_appendix (pad8 y)
  rw [e]
  exact matrix_analytic (weight_analytic (ha.eventually.mono fun _ h => h.match_weights)).field

private def ofRows (n : ℕ) : Band.Family (2*n+1) →ₗ[ℝ] Rigid.Mat n where
  toFun v := Matrix.of fun i j => v j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Analytic continuation through any chosen orthonormal frame. -/
theorem physical_frame (ha : AdmissibleAt n x) {U : Rigid.Mat n} {e : Site n → ℝ}
    (hU : Uᵀ * U = 1) (he : atField n x * U = U * diagonal e)
    (hi : Function.Injective e) :
    ∃ (r : GapVector → Site n → ℝ) (V : GapVector → Rigid.Mat n),
      r x = e ∧ V x = U ∧ AnalyticAt ℝ r x ∧ ∀ᶠ y in 𝓝 x, FrameAt r V y := by
  let w : Band.Family (2*n+1) := fun i j => U j i
  have hw : Band.OrthoRows w := by
    intro i j
    simpa only [w,Matrix.mul_apply,transpose_apply,one_apply] using
      congrArg (fun X : Rigid.Mat n => X i j) hU
  have hev (i) : Band.Eig (atField n x) (e i) (w i) := by
    intro j
    have hh := congrArg (fun X : Rigid.Mat n => X j i) he
    change (atField n x * U) j i = (U * diagonal e) j i at hh
    rw [Matrix.mul_apply,mul_diagonal,mul_comm (U j i)] at hh
    exact hh
  obtain ⟨s,v,hs,hv,hs',hv',hall⟩ := Band.analytic_eigenbasis_of_entries
    (A := atField n) (entry_analytic (atField_analytic ha)) (atField_symmetric n x)
    w e hi hw hev
  let T := fun y => ofRows n (v y)
  have heq (y) (i j : Site n) : T y i j = v y j i := rfl
  have ht : AnalyticAt ℝ T x := ((ofRows n).toContinuousLinearMap.analyticAt _).comp hv'
  refine ⟨s,T,hs,?_,hs',?_⟩
  · ext i j
    rw [heq,hv]
  filter_upwards [ha.eventually,hall,ht.eventually_analyticAt] with y hy hd han
  obtain ⟨_,ho,he'⟩ := hd (atField_symmetric n y)
  refine ⟨hy,han,?_,?_⟩
  · ext i j
    simpa only [Matrix.mul_apply,transpose_apply,heq,one_apply] using ho i j
  · ext i j
    rw [Matrix.mul_apply,mul_diagonal,heq,mul_comm (v y j i)]
    simp only [heq]
    exact he' j i

end Threshold.Physical
end SynchronousBinary.Tsirelson
