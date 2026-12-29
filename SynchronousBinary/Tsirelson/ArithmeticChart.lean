import SynchronousBinary.Tsirelson.ArithmeticSelection

/-! Appendix A.3, passage from the algebraic tests to Proposition 9.2
on a local inverse branch. The hypothesis of the main theorem is isolated
as a specialization condition. It contains no denominator or size bounds,
no restrictions on common factors between lengths, and no word conditions. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter Topology

variable {κ : Type*} [Fintype κ]

/-- Data on a chart with the eight selected gaps as coordinates. The other
positive gaps are indexed by κ. -/
structure GapChart (κ : Type*) where
  U : Set GapVector
  M : GapVector → GapArray
  R : GapVector → GapArray
  unused : GapVector → κ → ℝ
  isOpen : IsOpen U
  mcont : ContinuousOn M U
  rcont : ContinuousOn R U
  gcont : ContinuousOn unused U
  positive : ∀ z ∈ U, ∀ i, 0 < z i
  unused_pos : ∀ z ∈ U, ∀ j, 0 < unused z j
  signs : ∀ z ∈ U, signedGaps (limitingCoefficients z (M z))

namespace GapChart
variable (T : GapChart κ)

def coeff (a d : LengthVector) (c : ℝ) (n : ℕ) :=
  squareCoefficients (lengths a d n) (T.M (lineGaps a d c n)) (T.R (lineGaps a d c n))

def scaled (a d : LengthVector) (c : ℝ) (n : ℕ) :=
  scaledUnused c n (T.unused (lineGaps a d c n))

/-- Specializations on any positive arithmetic progression in a good direction.
The polynomial P records exceptional directions. -/
def Specializes (a : LengthVector) (P : MvPolynomial (Fin 8) ℤ) : Prop :=
  ∀ (d : LengthVector) (c : ℝ), 0 < c → (∀ i, 0 < d i) →
    MvPolynomial.eval (fun i => (d i : ℤ)) P ≠ 0 → limitGaps d c ∈ T.U →
    ∃ s : LineTests, ∀ r m : ℕ, 0 < m →
      ∃ᶠ n : ℕ in atTop, (∃ l : ℕ, n = r + l * m) ∧
        s.hold n (lengths a d n) (T.scaled a d c n) (T.coeff a d c n)

theorem along_line (a d : LengthVector) (hd : ∀ i, 0 < d i)
    {c : ℝ} (hc : 0 < c) (hz : limitGaps d c ∈ T.U) (s : LineTests) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (Pairwise fun i j => Nat.Coprime (lengths a d n i) (lengths a d n j)) →
      s.hold n (lengths a d n) (T.scaled a d c n) (T.coeff a d c n) →
      Selected k n C (n * c) (lengths a d n) (T.unused (lineGaps a d c n)) (T.coeff a d c n) := by
  have hu := T.isOpen.mem_nhds hz
  have ht := tendsto_lineGaps a d hd c
  have hm := (T.mcont.continuousAt hu).tendsto.comp ht
  have hr := (T.rcont.continuousAt hu).tendsto.comp ht
  have hg := (T.gcont.continuousAt hu).tendsto.comp ht
  have hs := T.signs _ hz
  have hQ : signedGaps (fun i => c * limitingCoefficients (limitGaps d c) (T.M (limitGaps d c)) i) :=
    ⟨mul_pos hc hs.1, fun i hi hi' => mul_neg_of_pos_of_neg hc (hs.2 i hi hi')⟩
  exact eventually_selected s a d hd hc hg (T.unused_pos _ hz) (q := T.coeff a d c)
    hQ (tendsto_squareCoefficients a d hd hc hm hr)

/-- In every neighborhood inside the chart, a single integer line supplies
arbitrarily large parameters satisfying all arithmetic conclusions of 9.2.
The constants are chosen once for the line and work simultaneously for both pairs. -/
theorem dense_selection (a : LengthVector) (ha : ∀ i, a i ≡ 1 [MOD 210])
    (P : MvPolynomial (Fin 8) ℤ) (hP : P ≠ 0) (hs : T.Specializes a P)
    {z : GapVector} (hz : z ∈ T.U) (V : Set GapVector) (hV : V ∈ 𝓝 z) :
    ∃ (d : LengthVector) (c : ℝ) (k : ℕ) (C : ℝ),
      0 < c ∧ (∀ i, 0 < d i) ∧ 0 < C ∧ limitGaps d c ∈ T.U ∩ V ∧
      ∃ᶠ n : ℕ in atTop, lineGaps a d c n ∈ T.U ∩ V ∧
        Selected k n C (n * c) (lengths a d n) (T.unused (lineGaps a d c n)) (T.coeff a d c n) := by
  have hpos (i : Fin 8) : 0 < a i := Nat.pos_of_ne_zero fun hz => by
    have h := ha i
    rw [hz] at h
    exact (by decide : ¬ 0 ≡ 1 [MOD 210]) h
  obtain ⟨W,hW,hopen,hzW⟩ := mem_nhds_iff.mp (inter_mem (T.isOpen.mem_nhds hz) hV)
  obtain ⟨d,c,hc,hd,hcop,hdiff,hpoly,hlim⟩ :=
    integer_direction a hpos P hP z (T.positive z hz) W (hopen.mem_nhds hzW)
  have hlim' : limitGaps d c ∈ T.U ∩ V := hW hlim
  obtain ⟨s,hs'⟩ := hs d c hc hd hpoly hlim'.1
  obtain ⟨r,m,hm,hpr⟩ := eight_coprime_progression a d ha hcop hdiff
  obtain ⟨k,C,hC,he⟩ := T.along_line a d hd hc hlim'.1 s
  refine ⟨d,c,k,C,hc,hd,hC,hlim',?_⟩
  have hev := (tendsto_lineGaps a d hd c).eventually_mem (hopen.mem_nhds hlim)
  apply ((hs' r m hm).and_eventually (hev.and he)).mono
  rintro n ⟨⟨⟨l,rfl⟩,ht⟩,hw,hh⟩
  exact ⟨hW hw, hh (hpr l) ht⟩

end GapChart

end SynchronousBinary.Tsirelson.Word
