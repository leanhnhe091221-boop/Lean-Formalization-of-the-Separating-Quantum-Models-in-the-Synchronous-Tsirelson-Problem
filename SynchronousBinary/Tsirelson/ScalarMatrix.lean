import SynchronousBinary.Tsirelson.ScalarModel
import SynchronousBinary.Tsirelson.WordShiftLimit
import SynchronousBinary.Tsirelson.Embedding
import SynchronousBinary.Tsirelson.WordShiftCorner

/-! ## Closure under corner and amplification in the matrix-limit class -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace

open MatrixAnalysis Filter Word
set_option synthInstance.maxHeartbeats 180000
variable {U : Ultrafilter ℕ}

def ofMatrix (C : MatrixState U) : Model :=
  ⟨_,C.M,C.τ,C.unit,C.tr,C.faithful,C.normal⟩

def Matricial (U : Ultrafilter ℕ) (N : Model) : Prop :=
  ∃ C : MatrixState U, N = ofMatrix C

theorem matrix_corners (hU : (U : Filter ℕ) ≤ atTop) : HasCorners (Matricial U) := by
  rintro _ ⟨C,rfl⟩ p hp h
  obtain ⟨f⟩ := C.corner hU p hp h
  exact ⟨ofMatrix f.D,⟨f.D,rfl⟩,⟨f.incl,f.unit,f.inj,f.onto,f.trace⟩⟩

theorem matrix_amplifications (hU : (U : Filter ℕ) ≤ atTop) :
    HasAmplifications (Matricial U) := by
  rintro _ ⟨C,rfl⟩ k hk
  let D := matrixState (fun n => k * C.dims n) (fun n => Nat.mul_pos hk (C.hd n)) U hU
  obtain ⟨f,hf⟩ := Amplify.quotient_hom C.dims C.hd U hk
  let g := Amplify.onEntries (k:=k) C.quotient.symm.toStarAlgHom
  let φ := D.quotient.toStarAlgHom.comp (f.comp g)
  refine ⟨ofMatrix D,φ,⟨D,rfl⟩,fun X => ?_⟩
  change (k : ℂ) * D.τ (D.quotient (f (g X))) = ∑ i, C.τ (X i i)
  rw [D.preserves]
  have h : matrixUltratrace D.dims D.hd U (f (g X)) =
      (∑ i, matrixUltratrace C.dims C.hd U (g X i i)) / k := hf _
  rw [h,mul_div_cancel₀ _ (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change matrixUltratrace C.dims C.hd U (C.quotient.symm (X i i)) = _
  rw [← C.preserves,C.quotient.apply_symm_apply]

end SynchronousBinary.Tsirelson.ScalarTrace
