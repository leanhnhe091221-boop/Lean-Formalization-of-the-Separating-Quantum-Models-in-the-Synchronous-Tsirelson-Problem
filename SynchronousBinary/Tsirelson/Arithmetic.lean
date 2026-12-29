import SynchronousBinary.Tsirelson.ArithmeticTests
import SynchronousBinary.Tsirelson.ArithmeticHilbert
import SynchronousBinary.Tsirelson.ArithmeticSymmetry

/-! The specialization step of Appendix A.3, from primitive-element data
on a line through an irreducible base point to dense arithmetic choices
on a gap chart. -/

set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Polynomial Topology

/-- Cleared primitive-element equation, with a chosen root x corresponding
to the branch in use. The root labeling at infinity may be independent of x. -/
structure PrimitiveLine (D : ℕ) (x : ℕ → ℂ) where
  positive : 0 < D
  P : ℕ → ℤ[X]
  polynomial : PolynomialFamily P
  monic : ∀ n, (P n).Monic
  base : Irreducible ((P 0).map (algebraMap ℤ ℚ))
  roots : ℕ → Fin D → ℂ
  meromorphic : ∀ i, MeromorphicInfinity (fun n => roots n i)
  split : ∀ᶠ n in atTop, (P n).map (Int.castRingHom ℂ) = rootBlock Finset.univ (roots n)
  equation : ∀ᶠ n in atTop, aeval (x n) ((P n).map (algebraMap ℤ ℚ)) = 0

theorem PrimitiveLine.full_degree {D : ℕ} {x : ℕ → ℂ}
    (f : PrimitiveLine D x) (r m : ℕ) (hm : 0 < m) :
    ∃ᶠ n : ℕ in atTop, (∃ l : ℕ, n = r + l * m) ∧ FullDegree D (x n) := by
  have : Nonempty (Fin D) := ⟨⟨0,f.positive⟩⟩
  have h := irreducible_on_line f.P f.polynomial f.monic f.base f.roots f.meromorphic f.split r m hm
  apply (h.and_eventually f.equation).mono
  rintro n ⟨⟨hn,hi,hd⟩,he⟩
  rw [Fintype.card_fin] at hd
  exact ⟨hn,_,(f.monic n).map (algebraMap ℤ ℚ),hi,hd,he⟩

namespace GapChart

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (T : GapChart κ)

/-- Algebraic data used for specialization. Independent cases are given
by polynomial power coordinates with one nonzero minor. Rational cases
are given by coprime polynomial presentations on the line. -/
def LineData (a d : LengthVector) (c : ℝ) : Prop :=
  ∃ (D : ℕ) (x : ℕ → ℂ), Nonempty (PrimitiveLine D x) ∧
    UnusedData D x (fun n => ∏ i, lengths a d n i) (T.scaled a d c) ∧
    RatioData D x (fun n => |T.coeff a d c n 0|) (fun n => |T.coeff a d c n 6|) ∧
    RatioData D x (fun n => |T.coeff a d c n 1|) (fun n => |T.coeff a d c n 5|)

variable [Nonempty κ]

theorem specializes_of_line_data (a : LengthVector) (P : MvPolynomial (Fin 8) ℤ)
    (h : ∀ (d : LengthVector) (c : ℝ), 0 < c → (∀ i, 0 < d i) →
      MvPolynomial.eval (fun i => (d i : ℤ)) P ≠ 0 → limitGaps d c ∈ T.U →
      T.LineData a d c) :
    T.Specializes a P := by
  intro d c hc hd hp hz
  obtain ⟨D,x,⟨f⟩,hu,h₁,h₂⟩ := h d c hc hd hp hz
  obtain ⟨u,hu'⟩ := hu.test
  obtain ⟨t₁,ht₁⟩ := h₁.test
  obtain ⟨t₂,ht₂⟩ := h₂.test
  refine ⟨⟨u,t₁,t₂⟩,?_⟩
  intro r m hm
  apply ((f.full_degree r m hm).and_eventually
    (hu'.and (ht₁.and (ht₂.and (eventually_gt_atTop 0))))).mono
  rintro n ⟨⟨hn,hdeg⟩,huₙ,h₁ₙ,h₂ₙ,hn'⟩
  have hpos : 0 < ∏ i, lengths a d n i := by
    apply Finset.prod_pos
    intro i _
    exact Nat.add_pos_right _ (Nat.mul_pos hn' (hd i))
  have hi := huₙ hpos hdeg
  exact ⟨hn,hi.1,hi.2,h₁ₙ hdeg,h₂ₙ hdeg⟩

theorem dense_selection_of_line_data (a : LengthVector) (ha : ∀ i, a i ≡ 1 [MOD 210])
    (P : MvPolynomial (Fin 8) ℤ) (hP : P ≠ 0)
    (h : ∀ (d : LengthVector) (c : ℝ), 0 < c → (∀ i, 0 < d i) →
      MvPolynomial.eval (fun i => (d i : ℤ)) P ≠ 0 → limitGaps d c ∈ T.U →
      T.LineData a d c)
    {z : GapVector} (hz : z ∈ T.U) (V : Set GapVector) (hV : V ∈ 𝓝 z) :
    ∃ (d : LengthVector) (c : ℝ) (k : ℕ) (C : ℝ),
      0 < c ∧ (∀ i, 0 < d i) ∧ 0 < C ∧ limitGaps d c ∈ T.U ∩ V ∧
      ∃ᶠ n : ℕ in atTop, lineGaps a d c n ∈ T.U ∩ V ∧
        Selected k n C (n * c) (lengths a d n) (T.unused (lineGaps a d c n)) (T.coeff a d c n) :=
  T.dense_selection a ha P hP (T.specializes_of_line_data a P h) hz V hV

end GapChart

end SynchronousBinary.Tsirelson.Word
