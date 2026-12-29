import SynchronousBinary.Tsirelson.WordCoordinateRatio

/-! From primitive coordinates on the inverse chart to the simultaneous
density conclusion of Proposition 9.2. No irreducible specialization,
discriminant exclusion, line-degree or denominator estimate is assumed. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Polynomial Topology

namespace GapChart

variable {κ : Type*} {T : GapChart κ}
variable {D : ℕ} {E : GapPolynomial} {x : SampleFunction ℂ}

/-- Each ratio either has an independent pair of coordinate columns
or is a reduced rational function of denominator degree at least two.
The signed alternatives do not require division by a coefficient on
the entire chart: it is nonzero eventually on every line. -/
inductive RatioCoordinates (T : GapChart κ) (E : GapPolynomial) (D : ℕ)
    (x : SampleFunction ℂ) (i j : Fin 8) : Prop
  | inl (h : T.Coordinates E D x (fun p H => ![(1 : ℝ),T.magnitude i p H / T.magnitude j p H]))
  | inr (h : ∃ F : GapFraction (Fin 8), ∀ p H, T.sample E p H →
      T.magnitude i p H / T.magnitude j p H = |F.value p|)
  | of_pair (hi : i = 0 ∨ i = 1) (hj : j = 5 ∨ j = 6)
      (h : T.Coordinates E D x (fun p H =>
        ![T.coefficientSample p H j / (selectedVector p H 7),
          T.coefficientSample p H i / (selectedVector p H 7)]))
  | of_fraction (hi : i = 0 ∨ i = 1) (hj : j = 5 ∨ j = 6) (F : GapFraction (Fin 8))
      (h : ∀ p H, T.sample E p H →
        T.coefficientSample p H i / (selectedVector p H 7) =
          F.value p * (T.coefficientSample p H j / (selectedVector p H 7)))

theorem RatioCoordinates.mono {F : GapPolynomial} {i j : Fin 8}
    (h : T.RatioCoordinates E D x i j)
    (hEF : ∀ p H, T.sample F p H → T.sample E p H) :
    T.RatioCoordinates F D x i j := by
  have hc {v : SampleFunction (Fin 2 → ℝ)} (hv : T.Coordinates E D x v) :
      T.Coordinates F D x v := by
    obtain ⟨A,η,L,hA,ha⟩ := hv
    exact ⟨A,η,L,hA,fun p H hp => ha p H (hEF p H hp)⟩
  cases h with
  | inl hv => exact .inl (hc hv)
  | inr hv =>
    obtain ⟨G,hg⟩ := hv
    exact .inr ⟨G,fun p H hp => hg p H (hEF p H hp)⟩
  | of_pair hi hj hv => exact .of_pair hi hj (hc hv)
  | of_fraction hi hj G hg => exact .of_fraction hi hj G (fun p H hp => hg p H (hEF p H hp))

theorem RatioCoordinates.restrict (hE : E ≠ 0) {i j : Fin 8}
    (h : T.RatioCoordinates E D x i j) :
    GenericLines T (fun a d c => RatioData D (sampleLine x a d c)
      (fun n => |T.coeff a d c n i|) (fun n => |T.coeff a d c n j|)) := by
  cases h with
  | inl hp => exact (hp.restrict hE).mono fun _ _ _ h => .inl h
  | inr hf =>
    obtain ⟨F,hF⟩ := hf
    apply ((GenericLines.samples T hE).and (GenericLines.fraction T F)).mono
    rintro a d c ⟨hs,⟨r,hr⟩⟩
    refine .inr ⟨r,?_⟩
    filter_upwards [hs] with n hn
    rw [← hr]
    exact hF _ _ hn
  | of_pair hi hj hp => exact ratio_lines_of_pair hE hi hj hp
  | of_fraction _ hj F hF => exact ratio_lines_of_fraction hE hj F hF

variable [Fintype κ] [DecidableEq κ]

def UnusedCoordinates (T : GapChart κ) (E : GapPolynomial) (D : ℕ) (x : SampleFunction ℂ) :
    Prop :=
  T.Coordinates E D x (fun p H => augmented (T.unusedSample p H)) ∨
    ∃ (j : κ) (F : GapFraction (Fin 8)),
      T.Coordinates E D x (fun p H => omitted j (T.unusedSample p H)) ∧
      ∀ p H, T.sample E p H → (∑ i, T.unusedSample p H i) * (∏ i, p i) = F.value p

theorem UnusedCoordinates.restrict (hE : E ≠ 0) (h : T.UnusedCoordinates E D x) :
    GenericLines T (fun a d c => UnusedData D (sampleLine x a d c)
      (fun n => ∏ i, lengths a d n i) (T.scaled a d c)) := by
  rcases h with hp | ⟨j,F,hp,hF⟩
  · exact (hp.restrict hE).mono fun _ _ _ h => .inl h
  apply ((hp.restrict hE).and ((GenericLines.samples T hE).and (GenericLines.fraction T F))).mono
  rintro a d c ⟨hb,hs,⟨r,hr⟩⟩
  refine .inr ⟨r,j,hb,?_⟩
  filter_upwards [hs] with n hn
  rw [← hr]
  exact hF _ _ hn

/-- The algebraic input at ordinary points of the chart. Here p is the
vector of reciprocal gaps after scaling the field by 1/H. -/
structure AlgebraicData (T : GapChart κ) where
  degree : ℕ
  family : WeightedEquation degree
  excluded : GapPolynomial
  nonzero : excluded ≠ 0
  primitive : SampleFunction ℂ
  equation : ∀ p H, T.sample excluded p H →
    aeval (primitive p H) ((family.F p).map (algebraMap ℤ ℚ)) = 0
  unused : T.UnusedCoordinates excluded degree primitive
  first : T.RatioCoordinates excluded degree primitive 0 6
  second : T.RatioCoordinates excluded degree primitive 1 5

namespace AlgebraicData

theorem branch (B : T.AlgebraicData) :
    ∃ A : PrimitiveFamily B.degree, GenericLines T (A.Branch T) := by
  obtain ⟨A,hA⟩ := B.family.family
  have hreg : GenericLines T (fun _ d _ => ∃ z : LengthVector → ℕ → Fin B.degree → ℂ,
      (∀ i, PolarSlices B.family.weight (fun b n => z b n i)) ∧
      ∀ a, ∀ᶠ n in atTop, (B.family.F (lengths a d n)).map (Int.castRingHom ℂ) =
        rootBlock Finset.univ (z a n)) := by
    obtain ⟨G,hG,hg⟩ := B.family.regular_directions
    obtain ⟨P,hP,hp⟩ := direction_exclusion G hG
    exact ⟨1,one_ne_zero,fun _ _ => ⟨P,hP,fun d _ _ _ hd _ => hg d (hp d hd)⟩⟩
  refine ⟨A,?_⟩
  have hv := (B.unused.restrict B.nonzero).and
    ((B.first.restrict B.nonzero).and (B.second.restrict B.nonzero))
  apply (hreg.and ((GenericLines.samples T B.nonzero).and hv)).mono
  rintro a d c ⟨⟨z,hz,hs⟩,he,hcoord⟩
  refine ⟨z a,sampleLine B.primitive a d c,fun i => (hz i).meromorphic a,?_,?_,hcoord⟩
  · rw [hA]
    exact hs a
  · rw [hA]
    filter_upwards [he] with n hn
    exact B.equation _ _ hn

variable [Nonempty κ]

theorem specializes (B : T.AlgebraicData) :
    ∃ (a : LengthVector) (P : MvPolynomial (Fin 8) ℤ),
      T.Specializes a P ∧ (∀ i, a i ≡ 1 [MOD 210]) ∧ P ≠ 0 := by
  obtain ⟨A,G,hG,h⟩ := B.branch
  obtain ⟨a,ha,he,hi⟩ := A.base_point G hG
  obtain ⟨P,hP,hp⟩ := h a he
  exact ⟨a,P,T.specializes_of_line_data a P
    (fun d c hc hd hne hz => A.line_data hi (hp d c hc hd hne hz)),ha,hP⟩

/-- Proposition 9.2 on any inverse chart carrying the algebraic data.
All lengths are at least n and the same exponent and constant work for
both pairs along the chosen line. -/
theorem dense_selection (B : T.AlgebraicData)
    {z : GapVector} (hz : z ∈ T.U) (V : Set GapVector) (hV : V ∈ 𝓝 z) :
    ∃ (a d : LengthVector) (c : ℝ) (k : ℕ) (C : ℝ),
      (∀ i, a i ≡ 1 [MOD 210]) ∧ 0 < c ∧ (∀ i, 0 < d i) ∧ 0 < C ∧
      limitGaps d c ∈ T.U ∩ V ∧
      ∃ᶠ n : ℕ in atTop, lineGaps a d c n ∈ T.U ∩ V ∧
        Selected k n C (n * c) (lengths a d n) (T.unused (lineGaps a d c n)) (T.coeff a d c n) := by
  obtain ⟨a,P,h,ha,hP⟩ := B.specializes
  obtain ⟨d,c,k,C,hc,hd,hC,hlim,hsel⟩ := T.dense_selection a ha P hP h hz V hV
  exact ⟨a,d,c,k,C,ha,hc,hd,hC,hlim,hsel⟩

end AlgebraicData
end GapChart
end SynchronousBinary.Tsirelson.Word
