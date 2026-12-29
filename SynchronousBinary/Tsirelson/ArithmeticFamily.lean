import SynchronousBinary.Tsirelson.Arithmetic
import SynchronousBinary.Tsirelson.ArithmeticPolarRoots

/-! Joint use of the multivariate and the univariate specialization
arguments. Here it is the original multivariate equation that must be
irreducible. No specialized irreducibility is an input. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Polynomial Topology

/-- Cleared equation of a primitive element, with analytic branches in
one reciprocal chart. D is the degree in the primitive variable. -/
structure PrimitiveFamily (D : ℕ) where
  positive : 0 < D
  equation : Polynomial (RationalParameters (Fin 8))
  monic : equation.Monic
  irreducible : Irreducible equation
  F : LengthVector → ℤ[X]
  integral_monic : ∀ b, (F b).Monic
  evaluation : ∀ b, (F b).map (algebraMap ℤ ℚ) = equation.map (evalAt b)
  direction : LengthVector
  weight : ℕ
  labels : LengthVector → ℕ → Fin D → ℂ
  analytic : ∀ i, PolarSlices weight (fun b n => labels b n i)
  split : ∀ a, ∀ᶠ n in atTop,
    (F (lengths a direction n)).map (Int.castRingHom ℂ) = rootBlock Finset.univ (labels a n)

namespace PrimitiveFamily
variable {D : ℕ} (A : PrimitiveFamily D)

theorem base_point (E : RationalParameters (Fin 8)) (hE : E ≠ 0) :
    ∃ a : LengthVector, (∀ i, a i ≡ 1 [MOD 210]) ∧ evalAt a E ≠ 0 ∧
      Irreducible ((A.F a).map (algebraMap ℤ ℚ)) := by
  have : Nonempty (Fin D) := ⟨⟨0,A.positive⟩⟩
  obtain ⟨a,ha,he,hi,_⟩ := irreducible_polar A.equation A.monic A.irreducible A.F
    A.integral_monic A.evaluation A.direction A.weight A.labels A.analytic A.split E hE 210
    (by decide)
  exact ⟨a,ha,he,hi⟩

theorem restrict (a d : LengthVector) : PolynomialFamily (fun n => A.F (lengths a d n)) := by
  intro j
  refine ⟨restrictTo a d (A.equation.coeff j),?_⟩
  intro n
  rw [eval_restrict]
  have ht := congrArg (fun p : ℚ[X] => p.coeff j) (A.evaluation (affinePoint a d n))
  simp only [coeff_map,algebraMap_int_eq,Int.coe_castRingHom] at ht
  exact ht

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Data of the algebraic inverse branch on one line. -/
def Branch (T : GapChart κ) (a d : LengthVector) (c : ℝ) : Prop :=
  ∃ (z : ℕ → Fin D → ℂ) (x : ℕ → ℂ),
    (∀ i, MeromorphicInfinity (fun n => z n i)) ∧
    (∀ᶠ n in atTop, (A.F (lengths a d n)).map (Int.castRingHom ℂ) =
      rootBlock Finset.univ (z n)) ∧
    (∀ᶠ n in atTop, aeval (x n) ((A.F (lengths a d n)).map (algebraMap ℤ ℚ)) = 0) ∧
    UnusedData D x (fun n => ∏ i, lengths a d n i) (T.scaled a d c) ∧
    RatioData D x (fun n => |T.coeff a d c n 0|) (fun n => |T.coeff a d c n 6|) ∧
    RatioData D x (fun n => |T.coeff a d c n 1|) (fun n => |T.coeff a d c n 5|)

theorem line_data {T : GapChart κ} {a d : LengthVector} {c : ℝ}
    (hi : Irreducible ((A.F a).map (algebraMap ℤ ℚ))) (h : A.Branch T a d c) :
    T.LineData a d c := by
  obtain ⟨z,x,hz,hs,he,hu,h₁,h₂⟩ := h
  have h0 : lengths a d 0 = a := _root_.funext fun i => by simp [lengths]
  refine ⟨D,x,⟨⟨A.positive,_,A.restrict a d,fun _ => A.integral_monic _,?_,z,hz,hs,he⟩⟩,
    hu,h₁,h₂⟩
  rw [h0]
  exact hi

/-- Proposition 9.2 on a chart admitting a multivariate primitive family.
The starting point, the direction, the arithmetic progression, and all
arbitrarily large integer parameters are outputs. -/
theorem dense_selection [Nonempty κ] (T : GapChart κ)
    (E : RationalParameters (Fin 8)) (hE : E ≠ 0)
    (h : ∀ a : LengthVector, evalAt a E ≠ 0 →
      ∃ P : MvPolynomial (Fin 8) ℤ, P ≠ 0 ∧
        ∀ (d : LengthVector) (c : ℝ), 0 < c → (∀ i, 0 < d i) →
          MvPolynomial.eval (fun i => (d i : ℤ)) P ≠ 0 → limitGaps d c ∈ T.U →
          A.Branch T a d c)
    {z : GapVector} (hz : z ∈ T.U) (V : Set GapVector) (hV : V ∈ 𝓝 z) :
    ∃ (a d : LengthVector) (c : ℝ) (k : ℕ) (C : ℝ),
      (∀ i, a i ≡ 1 [MOD 210]) ∧ 0 < c ∧ (∀ i, 0 < d i) ∧ 0 < C ∧
      limitGaps d c ∈ T.U ∩ V ∧
      ∃ᶠ n : ℕ in atTop, lineGaps a d c n ∈ T.U ∩ V ∧
        Selected k n C (n * c) (lengths a d n) (T.unused (lineGaps a d c n)) (T.coeff a d c n) := by
  obtain ⟨a,ha,he,hi⟩ := A.base_point E hE
  obtain ⟨P,hP,hbranch⟩ := h a he
  obtain ⟨d,c,k,C,hc,hd,hC,hlim,hsel⟩ := T.dense_selection_of_line_data a ha P hP
    (fun d c hc hd hp hz => A.line_data hi (hbranch d c hc hd hp hz)) hz V hV
  exact ⟨a,d,c,k,C,ha,hc,hd,hC,hlim,hsel⟩

end PrimitiveFamily
end SynchronousBinary.Tsirelson.Word
