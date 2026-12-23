import Mathlib.Data.Sum.Basic

/-! The lawful Sum Boolean equality instance needed on the pinned Lean version. -/

namespace SynchronousBinary

instance sumLawfulBEq {α β : Type*} [BEq α] [BEq β] [LawfulBEq α] [LawfulBEq β] :
    LawfulBEq (α ⊕ β) where
  eq_of_beq := by
    intro a b h
    cases a with
    | inl a => cases b with
      | inl b => exact congrArg Sum.inl (eq_of_beq h)
      | inr b => exact Bool.noConfusion h
    | inr a => cases b with
      | inl b => exact Bool.noConfusion h
      | inr b => exact congrArg Sum.inr (eq_of_beq h)
  rfl := by
    intro a
    cases a with
    | inl a => exact beq_self_eq_true a
    | inr b => exact beq_self_eq_true b


end SynchronousBinary
