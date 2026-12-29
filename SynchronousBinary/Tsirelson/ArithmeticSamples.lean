import SynchronousBinary.Tsirelson.ArithmeticWeighted

/-! The inverse chart is evaluated at length vectors b and threshold H,
away from a single exceptional polynomial. The hypotheses in this file
refer to the original multivariate equation and its coordinates. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Polynomial Filter Topology

abbrev GapPolynomial := RationalParameters (Fin 8)

/-- A cleared primitive equation. The root variable has a fixed weight
under simultaneous dilation of the reciprocal-gap parameters. -/
structure WeightedEquation (D : ℕ) where
  positive : 0 < D
  P : Polynomial GapPolynomial
  monic : P.Monic
  irreducible : Irreducible P
  degree : P.natDegree = D
  weight : ℕ
  law : WeightLaw P D weight
  F : LengthVector → ℤ[X]
  integral_monic : ∀ b, (F b).Monic
  evaluation : ∀ b, (F b).map (algebraMap ℤ ℚ) = P.map (evalAt b)

namespace WeightedEquation

variable {D : ℕ} (A : WeightedEquation D)

theorem regular_directions :
    ∃ E : GapPolynomial, E ≠ 0 ∧ ∀ d, evalAt d E ≠ 0 →
      ∃ z : LengthVector → ℕ → Fin D → ℂ,
        (∀ i, PolarSlices A.weight (fun b n => z b n i)) ∧
        ∀ a, ∀ᶠ n in atTop, (A.F (lengths a d n)).map (Int.castRingHom ℂ) =
          rootBlock Finset.univ (z a n) := by
  obtain ⟨E,hE,he⟩ := generic_simple A.P A.monic A.irreducible
    (by rw [A.degree]; exact A.positive.ne')
  exact ⟨E,hE,fun d hd => regular_polar A.P A.monic D A.weight A.degree A.law
    A.F A.evaluation d (he d hd)⟩

theorem family : ∃ B : PrimitiveFamily D, B.F = A.F := by
  obtain ⟨E,hE,he⟩ := A.regular_directions
  obtain ⟨d,_,hd⟩ := coset_rational E hE 1 one_pos
  obtain ⟨z,hz,hs⟩ := he d hd
  exact ⟨⟨A.positive,A.P,A.monic,A.irreducible,A.F,A.integral_monic,A.evaluation,d,
    A.weight,z,hz,hs⟩,rfl⟩

end WeightedEquation

abbrev SampleFunction (X : Type*) := LengthVector → ℝ → X
def selectedVector (p : LengthVector) (H : ℝ) : GapVector := fun i => H / p i
def sampleLine {X : Type*} (f : SampleFunction X) (a d : LengthVector) (c : ℝ) (n : ℕ) : X :=
  f (lengths a d n) (n * c)

namespace GapChart

variable {κ : Type*} (T : GapChart κ)

def sample (E : GapPolynomial) (p : LengthVector) (H : ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ 0 < H ∧ evalAt p E ≠ 0 ∧ selectedVector p H ∈ T.U

def coefficientSample (p : LengthVector) (H : ℝ) : GapVector :=
  squareCoefficients p (T.M (selectedVector p H)) (T.R (selectedVector p H))

def unusedSample (p : LengthVector) (H : ℝ) (j : κ) : ℝ :=
  T.unused (selectedVector p H) j / H

def magnitude (i : Fin 8) (p : LengthVector) (H : ℝ) : ℝ :=
  |T.coefficientSample p H i|

/-- Polynomial power coordinates, with one nonzero minor. Only
the product by a common scalar needs such a representation. -/
def Coordinates {J : Type*} [Fintype J] [DecidableEq J] (E : GapPolynomial)
    (D : ℕ) (x : SampleFunction ℂ) (v : SampleFunction (J → ℝ)) : Prop :=
  ∃ (A : Matrix J (Fin D) GapPolynomial) (η : J → Fin D) (L : SampleFunction ℂ),
    (A.submatrix id η).det ≠ 0 ∧
      ∀ p H, T.sample E p H → ∀ j, L p H * (v p H j : ℂ) =
        ∑ i : Fin D, evalAt p (A j i) • (x p H) ^ (i : ℕ)

theorem eventually_sample {E : GapPolynomial} {a d : LengthVector} {c : ℝ}
    (ha : evalAt a E ≠ 0) (hd : ∀ i, 0 < d i) (hc : 0 < c)
    (hz : limitGaps d c ∈ T.U) : ∀ᶠ n in atTop, T.sample E (lengths a d n) (n*c) := by
  filter_upwards [eventually_restrict a d E ha, eventually_gt_atTop 0,
    (tendsto_lineGaps a d hd c).eventually_mem (T.isOpen.mem_nhds hz)] with n hn hn' hh
  exact ⟨fun i => Nat.add_pos_right _ (Nat.mul_pos hn' (hd i)),by positivity,hn,hh⟩

end GapChart

/-- A condition on lines after a polynomial exclusion first at the base
point and then on the direction. -/
def GenericLines {κ : Type*} (T : GapChart κ) (R : LengthVector → LengthVector → ℝ → Prop) : Prop :=
  ∃ E : GapPolynomial, E ≠ 0 ∧ ∀ a, evalAt a E ≠ 0 →
    ∃ P : MvPolynomial (Fin 8) ℤ, P ≠ 0 ∧
      ∀ (d : LengthVector) (c : ℝ), 0 < c → (∀ i, 0 < d i) →
        MvPolynomial.eval (fun i => (d i : ℤ)) P ≠ 0 → limitGaps d c ∈ T.U → R a d c

namespace GenericLines

variable {κ : Type*} {T : GapChart κ} {R S : LengthVector → LengthVector → ℝ → Prop}

theorem mono (h : GenericLines T R) (hs : ∀ a d c, R a d c → S a d c) : GenericLines T S := by
  obtain ⟨E,hE,he⟩ := h
  refine ⟨E,hE,fun a ha => ?_⟩
  obtain ⟨P,hP,hp⟩ := he a ha
  exact ⟨P,hP,fun d c hc hd hne hz => hs a d c (hp d c hc hd hne hz)⟩

theorem and (h : GenericLines T R) (g : GenericLines T S) :
    GenericLines T (fun a d c => R a d c ∧ S a d c) := by
  obtain ⟨E,hE,he⟩ := h
  obtain ⟨F,hF,hf⟩ := g
  refine ⟨E*F,mul_ne_zero hE hF,fun a ha => ?_⟩
  rw [_root_.map_mul] at ha
  obtain ⟨ha₁,ha₂⟩ := mul_ne_zero_iff.mp ha
  obtain ⟨P,hP,hp⟩ := he a ha₁
  obtain ⟨Q,hQ,hq⟩ := hf a ha₂
  refine ⟨P*Q,mul_ne_zero hP hQ,?_⟩
  intro d c hc hd hne hz
  rw [_root_.map_mul] at hne
  obtain ⟨hd₁,hd₂⟩ := mul_ne_zero_iff.mp hne
  exact ⟨hp d c hc hd hd₁ hz,hq d c hc hd hd₂ hz⟩

theorem samples (T : GapChart κ) {E : GapPolynomial} (hE : E ≠ 0) :
    GenericLines T (fun a d c => ∀ᶠ n in atTop, T.sample E (lengths a d n) (n*c)) :=
  ⟨E,hE,fun _ ha => ⟨1,one_ne_zero,fun _ _ hc hd _ hz => T.eventually_sample ha hd hc hz⟩⟩

theorem fraction (T : GapChart κ) (F : GapFraction (Fin 8)) :
    GenericLines T (fun a d _ => ∃ r : RationalLine, ∀ n, F.value (lengths a d n) = r.value n) := by
  obtain ⟨E,hE,he⟩ := F.line
  refine ⟨E,hE,fun a ha => ?_⟩
  obtain ⟨P,hP,hp⟩ := he a ha
  exact ⟨P,hP,fun d _ _ _ hd _ => hp d hd⟩

end GenericLines

theorem GapChart.Coordinates.restrict {κ J : Type*} [Fintype J] [DecidableEq J]
    {T : GapChart κ} {E : GapPolynomial} (hE : E ≠ 0) {D : ℕ}
    {x : SampleFunction ℂ} {v : SampleFunction (J → ℝ)}
    (h : T.Coordinates E D x v) :
    GenericLines T (fun a d c => RealPowerData D (sampleLine x a d c) (sampleLine v a d c)) := by
  obtain ⟨A,η,L,hdet,he⟩ := h
  refine ⟨E * (A.submatrix id η).det,mul_ne_zero hE hdet,?_⟩
  intro a ha
  rw [_root_.map_mul] at ha
  obtain ⟨ha₁,ha₂⟩ := mul_ne_zero_iff.mp ha
  refine ⟨1,one_ne_zero,?_⟩
  intro d c hc hd _ hz
  let M := A.map (restrictTo a d)
  refine ⟨M,η,sampleLine L a d c,?_,?_⟩
  · change ((restrictTo a d).mapMatrix (A.submatrix id η)).det ≠ 0
    rw [← RingHom.map_det]
    intro hh
    have ht := eval_restrict a d (A.submatrix id η).det 0
    rw [hh,eval_zero,show affinePoint a d 0 = a from _root_.funext fun i => by
      simp [affinePoint]] at ht
    exact ha₂ ht.symm
  filter_upwards [T.eventually_sample ha₁ hd hc hz] with n hn
  intro j
  refine (he _ _ hn j).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  change evalAt (lengths a d n) (A j i) • _ =
    (restrictTo a d (A j i)).eval (n : ℚ) • _
  rw [eval_restrict]
  rfl

end SynchronousBinary.Tsirelson.Word
