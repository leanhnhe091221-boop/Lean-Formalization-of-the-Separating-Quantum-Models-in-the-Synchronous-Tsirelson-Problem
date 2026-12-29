import SynchronousBinary.Tsirelson.AppendixB2Size

/-! Quantitative continuity for all three parts of (15.2). -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB

variable {u v x y : ℤ → ℝ} {d : ℝ}

theorem mate_injective (b : ℤ) (_hb : b = 0 ∨ b = 1) : Function.Injective (mate b) := by
  intro i j h
  unfold mate at h
  split_ifs at h <;> omega

theorem Near.outer (hu : Near u x 1 d) :
    Near (fun z : ℤ × ℤ => rankOne u z.1 z.2) (fun z => rankOne x z.1 z.2) 1 (d+d) := by
  simpa only [rankOne, one_mul, mul_one] using hu.tensor hu

theorem Near.skew (hu : Near u x 1 d) :
    Near (fun z : ℤ × ℤ => skewJ u z.1 z.2) (fun z => skewJ x z.1 z.2) 1 (d+d) := by
  have h (n : ℤ) : |(n : ℝ)⁻¹| ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    rw [abs_inv]
    apply inv_le_one_of_one_le₀
    rw [← Int.cast_abs]
    exact_mod_cast (show 1 ≤ |n| by have := abs_pos.mpr hn; omega)
  simpa only [skewJ, div_eq_mul_inv] using
    hu.outer.weight (fun z => ((zig z.2 - zig z.1 : ℤ) : ℝ)⁻¹) (fun _ => h _)

theorem Near.comm (hu : Near u x 1 d) (b : ℤ) (hb : b = 0 ∨ b = 1) :
    Near (fun z : ℤ × ℤ => halfComm b u z.1 z.2) (fun z => halfComm b x z.1 z.2)
      2 (4*d) := by
  have h := hu.skew.comp (fun z : ℤ × ℤ => (z.1, mate b z.2)) (by
    intro i j he
    exact Prod.ext (Prod.mk.inj he).1 (mate_injective b hb (Prod.mk.inj he).2))
  have k := hu.skew.comp (fun z : ℤ × ℤ => (mate b z.1,z.2)) (by
    intro i j he
    exact Prod.ext (mate_injective b hb (Prod.mk.inj he).1) (Prod.mk.inj he).2)
  unfold halfComm
  convert h.sub k using 1 <;> ring

theorem Near.path_bound (hu : Near u x 1 d) (hv : Near v y 1 d) :
    |(∑' z : ℤ × ℤ, pathTerm u v z.1 z.2) - ∑' z : ℤ × ℤ, pathTerm x y z.1 z.2| ≤ 4*d := by
  let mask (z : ℤ × ℤ) : ℝ := if max z.1 z.2 % 2 = 0 then 0 else 1
  have h := hu.tensor hv
  have k := h.weight mask (by intro z; unfold mask; split <;> simp)
  have he (s t : ℤ → ℝ) (z : ℤ × ℤ) :
      s z.1 * t z.2 * (s z.1 * t z.2 * mask z) = pathTerm s t z.1 z.2 := by
    unfold mask pathTerm
    split <;> ring
  have hb := h.dot k
  simp only [he] at hb
  linarith only [hb]

private def mass (u : ℤ → ℝ) (i : ℤ) : ℝ := u i ^ 2 + 2 * u (i+1) ^ 2 + u (i+2) ^ 2

private theorem mass_bound (hu : Near u x 1 d) :
    Near (mass u) (mass x) 4 (8*d) := by
  have h (j : ℤ) := hu.outer.comp (fun i : ℤ => (i+j,i+j)) (by
    intro i k he
    exact add_right_cancel (congrArg Prod.fst he))
  convert (((h 0).add (h 1)).add ((h 1).add (h 2))) using 1
  · ext i; simp only [mass, rankOne, add_zero]; ring
  · ext i; simp only [mass, rankOne, add_zero]; ring
  · ring
  · ring

theorem Near.skew_bound (hu : Near u x 1 d) (hv : Near v y 1 d) :
    |(∑' i : ℤ, skewTerm u v i) - ∑' i : ℤ, skewTerm x y i| ≤ 16*d := by
  have h := hu.skew.comp (fun i : ℤ => (i,i+2))
    (fun _ _ he => congrArg Prod.fst he)
  have k := h.weight (fun i => if i % 2 = 0 then -1 else 1) (by intro i; split <;> simp)
  have hb := k.dot (mass_bound hv)
  unfold skewTerm
  unfold mass at hb
  linarith only [hb]

private theorem trace_bound {X Y A B : ℤ → ℤ → ℝ} {r s a b : ℝ}
    (h : Near (fun z : ℤ × ℤ => X z.1 z.2) (fun z => Y z.1 z.2) r a)
    (k : Near (fun z : ℤ × ℤ => A z.1 z.2) (fun z => B z.1 z.2) s b) :
    |tracePair X A - tracePair Y B| ≤ a*s + r*b :=
  h.dot (k.comp Prod.swap Prod.swap_injective)

theorem rawForm_lipschitz (hu : Near u x 1 d) (hv : Near v y 1 d) :
    |rawForm u v - rawForm x y| ≤ 38*d := by
  have h₁ := abs_le.mp (hu.path_bound hv)
  have h₂ := abs_le.mp (hu.skew_bound hv)
  have h₃ := abs_le.mp (trace_bound hu.outer (hv.comm 1 (.inr rfl)))
  have h₄ := abs_le.mp (trace_bound hu.outer (hv.comm 0 (.inl rfl)))
  have h₅ := abs_le.mp (trace_bound (hu.comm 1 (.inr rfl)) (hv.comm 0 (.inl rfl)))
  unfold rawForm
  rw [abs_le]
  constructor <;> linarith [hu.diff.nonneg]

theorem centralForm_lipschitz (hu : Near u x 1 d) (hv : Near v y 1 d) :
    |centralForm u v - centralForm x y| ≤ 38*d := by
  have h₁ := abs_le.mp (rawForm_lipschitz hu hv)
  have h₂ := abs_le.mp (rawForm_lipschitz hv hu)
  unfold centralForm
  rw [abs_le]
  constructor <;> linarith

end SynchronousBinary.Tsirelson.AppendixB
