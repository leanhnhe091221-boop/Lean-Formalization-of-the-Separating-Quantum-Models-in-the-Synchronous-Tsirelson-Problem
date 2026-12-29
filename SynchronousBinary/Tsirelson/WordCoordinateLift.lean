import SynchronousBinary.Tsirelson.WordCoordinateMinor
import SynchronousBinary.Tsirelson.ArithmeticTransport
import SynchronousBinary.Tsirelson.PermuteLift

/-! Specialization of a weighted primitive equation by an identity
in the normalized source coordinates. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.GapChart.Lifts
open Polynomial

variable {κ : Type*} {T : GapChart κ} {z : GapVector} {x : ℝ} {f : SampleFunction ℝ}

/-- Evaluation of a polynomial with parameter-dependent coefficients can
be transported using addition, multiplication and powers alone. -/
theorem eval_parameter (h : T.Lifts z x f) (P : Polynomial GapPolynomial) :
    T.Lifts z ((P.map (evReal (invGaps z))).eval x)
      (fun p H => aeval (f p H) (P.map (evalAt p))) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [Polynomial.map_add,eval_add,_root_.map_add]
    exact hp.add hq
  | monomial n a =>
    simp only [map_monomial,eval_monomial,aeval_monomial]
    exact (param T z a).mul (h.pow n)

/-- The same weighted equation holds at every admissible sample outside
one polynomial exceptional set. -/
theorem equation (h : T.Lifts z x f) (hg : T.IsGeneric z) {D : ℕ} (A : WeightedEquation D)
    (he : (A.P.map (evReal (invGaps z))).eval x = 0) :
    ∃ E : GapPolynomial, E ≠ 0 ∧ ∀ p H, T.sample E p H →
      aeval (f p H : ℂ) ((A.F p).map (algebraMap ℤ ℚ)) = 0 := by
  obtain ⟨E,hE,ha⟩ := (h.eval_parameter A.P).eq_samples (zero T z) hg he
  refine ⟨E,hE,?_⟩
  intro p H hs
  rw [A.evaluation]
  let e := IsScalarTower.toAlgHom ℚ ℝ ℂ
  change aeval (e (f p H)) (A.P.map (evalAt p)) = 0
  rw [aeval_algHom_apply, ha p H hs, _root_.map_zero]


/-- A full-rank matrix of power expansions at the generic point retains
the same coordinate identities on all samples outside one exceptional set. -/
theorem coordinates {J : Type*} [Fintype J] [DecidableEq J]
    (h : T.Lifts z x f) (hg : T.IsGeneric z)
    {v : J → ℝ} {r : SampleFunction (J → ℝ)}
    (hr : ∀ j, T.Lifts z (v j) (fun p H => r p H j))
    (D : ℕ) (hlin : LinearIndependent (parameterField (invGaps z)) v)
    (hv : ∀ j, ∃ p : Polynomial (parameterField (invGaps z)),
      p.natDegree < D ∧ Polynomial.aeval x p = v j) :
    ∃ E : GapPolynomial, E ≠ 0 ∧
      T.Coordinates E D (fun p H => (f p H : ℂ)) r := by
  obtain ⟨A,η,L,hA,_,he⟩ := coordinate_minor (invGaps z) v x D hlin hv
  have ht (j : J) : T.Lifts z (∑ i : Fin D, evReal (invGaps z) (A j i) * x ^ (i : ℕ))
      (fun p H => ∑ i : Fin D, (evalAt p (A j i) : ℝ) * (f p H) ^ (i : ℕ)) :=
    sum (r := fun i p H => (evalAt p (A j i) : ℝ) * (f p H) ^ (i : ℕ))
      (fun i => (param T z (A j i)).mul (h.pow i))
  choose E hE hP using fun j => ((param T z L).mul (hr j)).eq_samples (ht j) hg (he j)
  refine ⟨∏ j, E j,Finset.prod_ne_zero_iff.mpr (fun j _ => hE j), A,η,
    fun p _ => (evalAt p L : ℂ),hA,?_⟩
  intro p H hs j
  obtain ⟨hp,hH,hb,hy⟩ := hs
  rw [_root_.map_prod] at hb
  have hj := Finset.prod_ne_zero_iff.mp hb j (Finset.mem_univ j)
  have hc := congrArg Complex.ofReal (hP j p H ⟨hp,hH,hj,hy⟩)
  simpa only [Complex.ofReal_mul,Complex.ofReal_ratCast,Complex.ofReal_sum,Complex.ofReal_pow,
    Rat.smul_def] using hc

end SynchronousBinary.Tsirelson.Word.GapChart.Lifts
