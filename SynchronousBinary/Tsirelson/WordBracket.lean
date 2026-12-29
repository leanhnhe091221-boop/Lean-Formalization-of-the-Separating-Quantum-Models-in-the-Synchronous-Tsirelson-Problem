import SynchronousBinary.Tsirelson.ArithmeticDenominator
import SynchronousBinary.Tsirelson.WordTranslate

/-! Small adjacent primitive directions straddling an irrational null slope.
The construction uses the subtractive Euclidean algorithm. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Bracket
open Finset
variable {α β : ℝ}

private lemma nonzero (hβ : 0 < β) (h : Irrational (α/β)) (x y : ℕ) (hx : 0 < x) :
    α*x ≠ β*y := by
  intro he
  have hr : α/β ≠ (y : ℝ)/x := by simpa using h.ne_rational y x
  exact hr ((div_eq_div_iff hβ.ne' (by positivity)).mpr (he.trans (mul_comm _ _)))

private lemma reduce {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ n : ℕ, 0 ≤ a - n*b ∧ a - n*b < b := by
  let n := ⌊a/b⌋₊
  have h₁ := (le_div_iff₀ hb).mp (Nat.floor_le (show 0 ≤ a/b by positivity))
  have h₂ := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one (a/b))
  exact ⟨n, by unfold n; linarith,by unfold n; linarith⟩

/-- The columns (u,v), (w,z) have determinant one and small values of opposite signs. -/
theorem small (hα : 0 < α) (hβ : 0 < β) (h : Irrational (α/β))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u v w z : ℕ, u*z = v*w+1 ∧ 0 < α*u - β*v ∧ α*u - β*v < ε ∧
      0 < β*z - α*w ∧ β*z - α*w < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((α+β)/ε)
  suffices ∀ u v w z : ℕ, u*z = v*w+1 → 0 < α*u - β*v → 0 < β*z - α*w →
      α*u - β*v + (β*z - α*w) < n*ε →
      ∃ u v w z : ℕ, u*z = v*w+1 ∧ 0 < α*u - β*v ∧ α*u - β*v < ε ∧
        0 < β*z - α*w ∧ β*z - α*w < ε by
    exact this 1 0 0 1 rfl (by simpa) (by simpa) (by simpa using (div_lt_iff₀ hε).mp hn)
  clear hn
  induction n with
  | zero => intro u v w z he ha hb hh; simp at hh; linarith
  | succ n ih =>
    intro u v w z he ha hb hh
    rw [Nat.cast_succ] at hh
    have hu : 0 < u := Nat.pos_of_ne_zero (fun he' => by simp [he'] at he)
    have hz : 0 < z := Nat.pos_of_ne_zero (fun he' => by simp [he'] at he)
    by_cases h₁ : α*u - β*v < ε
    · obtain ⟨t,ht,hl⟩ := reduce hb ha
      have hn : β*(↑(z+t*v : ℕ) : ℝ) - α*(↑(w+t*u : ℕ) : ℝ) =
          β*z - α*w - t*(α*u - β*v) := by push_cast; ring
      have hp : 0 < β*(↑(z+t*v : ℕ) : ℝ) - α*(↑(w+t*u : ℕ) : ℝ) := by
        refine lt_of_le_of_ne (hn.symm ▸ ht) ?_
        intro h0
        have hw : 0 < w+t*u := Nat.pos_of_ne_zero (fun hw => by
          rw [hw,Nat.cast_zero,mul_zero,sub_zero] at h0
          exact (ne_of_lt (by positivity)) h0)
        exact nonzero hβ h _ _ hw (sub_eq_zero.mp h0.symm).symm
      refine ⟨u,v,w+t*u,z+t*v,?_,ha,h₁,hp,hn.symm ▸ hl.trans h₁⟩
      rw [mul_add,he]; ring
    by_cases h₂ : β*z - α*w < ε
    · obtain ⟨t,ht,hl⟩ := reduce ha hb
      have hn : α*(↑(u+t*w : ℕ) : ℝ) - β*(↑(v+t*z : ℕ) : ℝ) =
          α*u - β*v - t*(β*z - α*w) := by push_cast; ring
      have hp : 0 < α*(↑(u+t*w : ℕ) : ℝ) - β*(↑(v+t*z : ℕ) : ℝ) := by
        refine lt_of_le_of_ne (hn.symm ▸ ht) ?_
        exact fun h0 => nonzero hβ h _ _ (by positivity) (sub_eq_zero.mp h0.symm)
      refine ⟨u+t*w,v+t*z,w,z,?_,hp,hn.symm ▸ hl.trans h₂,hb,h₂⟩
      rw [add_mul,he]; ring
    rcases lt_trichotomy (α*u - β*v) (β*z - α*w) with ht|ht|ht
    · refine ih u v (w+u) (z+v) ?_ ha ?_ ?_
      · rw [mul_add,he]; ring
      · push_cast; linarith
      · push_cast; linarith
    · apply (nonzero hβ h (u+w) (v+z) (by positivity) ?_).elim
      push_cast; linarith
    · refine ih (u+w) (v+z) w z ?_ ?_ hb ?_
      · rw [add_mul,he]; ring
      · push_cast; linarith
      · push_cast; linarith

end SynchronousBinary.Tsirelson.Word.Bracket
