import SynchronousBinary.Tsirelson.ScalarTrace

/-! ## The trace condition at the root of (8.4)
Label the lower vertices by Option W, with none the empty word. Each
nonempty lower word and each top word has a unique parent. Summing the
diagonal recursion over all lower words cancels every internal term. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace

variable {A W T : Type*} [Ring A] [Algebra ℝ A] [Fintype W] [DecidableEq W] [Fintype T]

def childValue (G : Option W → A) (Q : Matrix T T A) : W ⊕ T → A
  | .inl u => G (some u)
  | .inr w => Q w w

omit [Algebra ℝ A] in
theorem root_recursion (G : Option W → A) (Q : Matrix T T A)
    (parent : W ⊕ T → Option W)
    (recursion : ∀ u, G u = 1 + ∑ v, if parent v = u then childValue G Q v else 0) :
    G none = Fintype.card (Option W) • (1 : A) + ∑ w, Q w w := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => recursion u)
  rw [Fintype.sum_option, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Finset.sum_comm] at h
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Fintype.sum_sum_type, childValue] at h
  apply add_right_cancel (b := ∑ u, G (some u))
  rw [h]
  abel

theorem top_partial_trace (G : Option W → A) (Q : Matrix T T A)
    (parent : W ⊕ T → Option W)
    (recursion : ∀ u, G u = 1 + ∑ v, if parent v = u then childValue G Q v else 0)
    (η r : ℝ) (normalization : r⁻¹ = Fintype.card (Option W) + η) :
    G none = r⁻¹ • (1 : A) ↔ (∑ w, Q w w) = η • (1 : A) := by
  rw [root_recursion G Q parent recursion, normalization, add_smul, Nat.cast_smul_eq_nsmul,
    add_right_inj]

end SynchronousBinary.Tsirelson.ScalarTrace
