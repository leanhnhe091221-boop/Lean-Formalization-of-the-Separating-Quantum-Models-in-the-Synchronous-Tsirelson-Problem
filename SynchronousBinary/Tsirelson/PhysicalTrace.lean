import SynchronousBinary.Tsirelson.PhysicalFrame

/-! Identification of the amplified conditional expectation with the
normalized physical partial trace. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace SynchronousBinary.Tsirelson.Physical
variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem partial_trace (X : Big ι A) :
    amplify E X = tensor (1 : Mat ι) ((Fintype.card ι : ℂ)⁻¹ • ∑ i, X i i) := by
  apply slice_ext
  intro φ
  rw [slice_amplify,E_apply,slice_tensor,map_smul,map_sum,smul_eq_mul,div_eq_inv_mul]
  rfl

theorem partial_trace_zero [Nonempty ι] (X : Big ι A) :
    amplify E X = 0 ↔ ∑ i, X i i = 0 := by
  rw [partial_trace]
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hi := congrFun (congrFun h i) i
    rw [tensor_apply,Matrix.one_apply_eq,one_smul,CStarMatrix.zero_apply,smul_eq_zero] at hi
    exact hi.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  · intro h
    rw [h,smul_zero]
    ext i j
    simp

end SynchronousBinary.Tsirelson.Physical
