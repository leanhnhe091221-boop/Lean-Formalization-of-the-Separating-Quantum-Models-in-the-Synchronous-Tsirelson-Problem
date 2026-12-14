import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic

/-! The finite-dimensional separation step in the simultaneous-tangent argument.
Only positive coefficients are tested on the one-sided (positive-part) coordinates.
The conclusion supplies one common comparison point, not one per coordinate. -/
noncomputable section
namespace SynchronousBinary.Six
open Set
variable {I J : Type*} [Fintype I] [Fintype J]

abbrev DataVec (I J : Type*) := (I → ℝ) × (J → ℝ)

private def lowerHull (K : Set (DataVec I J)) : Set (DataVec I J) :=
  {x | ∃ y ∈ K, x.1 = y.1 ∧ x.2 ≤ y.2}

omit [Fintype I] [Fintype J] in
private theorem lowerHull_closed {K : Set (DataVec I J)} (hK : IsCompact K) : IsClosed (lowerHull K) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set (DataVec I J × K) := {p | p.1.1 = p.2.val.1 ∧ p.1.2 ≤ p.2.val.2}
  have eqc : IsClosed {p : DataVec I J × K | p.1.1 = p.2.val.1} := isClosed_eq (by fun_prop) (by fun_prop)
  have lec : IsClosed {p : DataVec I J × K | p.1.2 ≤ p.2.val.2} := isClosed_le (by fun_prop) (by fun_prop)
  have hS : IsClosed S := eqc.inter lec
  have E : lowerHull K = Prod.fst '' S := by
    ext x
    constructor
    · rintro ⟨y, hy, he, hl⟩; exact ⟨⟨x, ⟨y, hy⟩⟩, ⟨he, hl⟩, rfl⟩
    · rintro ⟨⟨_, y⟩, ⟨he, hl⟩, rfl⟩; exact ⟨_, y.property, he, hl⟩
  rw [E]
  exact isClosedMap_fst_of_compactSpace _ hS

omit [Fintype I] [Fintype J] in
private theorem lowerHull_convex {K : Set (DataVec I J)} (hK : Convex ℝ K) : Convex ℝ (lowerHull K) := by
  rintro x ⟨p, hp, he, hl⟩ y ⟨q, hq, he', hl'⟩ a b ha hb hab
  refine ⟨a • p+b • q, hK hp hq ha hb hab, ?_, ?_⟩
  · change a • x.1+b • y.1 = _
    rw [he, he']; rfl
  · intro j
    exact add_le_add (mul_le_mul_of_nonneg_left (hl j) ha) (mul_le_mul_of_nonneg_left (hl' j) hb)

private theorem data_coeffs [DecidableEq I] [DecidableEq J] (L : DataVec I J →L[ℝ] ℝ) (x : DataVec I J) :
    L x = ∑ i, L (Pi.single i 1, 0) * x.1 i + ∑ j, L (0, Pi.single j 1) * x.2 j := by
  let v (i : I) : DataVec I J := x.1 i • (Pi.single i 1, 0)
  let w (j : J) : DataVec I J := x.2 j • (0, Pi.single j 1)
  have he : x = (∑ i, v i) + (∑ j, w j) := by
    apply Prod.ext
    · change x.1 = (AddMonoidHom.fst (I → ℝ) (J → ℝ)) ((∑ i, v i) + (∑ j, w j))
      rw [map_add, map_sum, map_sum]
      ext k; simp [v, w, Finset.sum_apply, Pi.single_apply, mul_ite]
    · change x.2 = (AddMonoidHom.snd (I → ℝ) (J → ℝ)) ((∑ i, v i) + (∑ j, w j))
      rw [map_add, map_sum, map_sum]
      ext k; simp [v, w, Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [he]
  simp only [v, w, map_add, map_sum, map_smul, smul_eq_mul, mul_comm]

/-- Hahn--Banach in the mixed equality/inequality form used in `tangent.tex`.
The support hypothesis is stated at every strict threshold, so no convention
about the supremum of an empty or unbounded set is involved. -/
theorem simultaneous_domination {K : Set (DataVec I J)} (hc : IsCompact K) (hv : Convex ℝ K)
    (hn : K.Nonempty) (e : I → ℝ) (f : J → ℝ)
    (support : ∀ (a : I → ℝ) (w : J → ℝ), (∀ j, 0 ≤ w j) → ∀ b : ℝ,
      b < ∑ i, a i*e i + ∑ j, w j*f j → ∃ x ∈ K, b < ∑ i, a i*x.1 i + ∑ j, w j*x.2 j) :
    ∃ x ∈ K, x.1 = e ∧ ∀ j, f j ≤ x.2 j := by
  classical
  suffices H : (e,f) ∈ lowerHull K by
    obtain ⟨x, hx, he, hf⟩ := H
    exact ⟨x, hx, he.symm, hf⟩
  by_contra outside
  obtain ⟨L, r, hL, hr⟩ := geometric_hahn_banach_closed_point (lowerHull_convex hv) (lowerHull_closed hc) outside
  let a (i : I) := L (Pi.single i 1, (0:J → ℝ))
  let w (j : J) := L ((0:I → ℝ), Pi.single j 1)
  have nonneg (j : J) : 0 ≤ w j := by
    by_contra! hj
    obtain ⟨p, hp⟩ := hn
    let t := (|L p - r| + 1) / (-w j)
    have ht : 0 ≤ t := div_nonneg (by positivity) (neg_nonneg.mpr hj.le)
    let d : DataVec I J := (0, Pi.single j 1)
    have below : p - t • d ∈ lowerHull K := by
      refine ⟨p, hp, ?_, ?_⟩
      · simp [d]
      · intro k
        change p.2 k - t*((Pi.single j 1 : J → ℝ) k) ≤ p.2 k
        have : 0 ≤ ((Pi.single j 1 : J → ℝ) k) := by by_cases e : k = j <;> simp [e]
        linarith [mul_nonneg ht this]
    have bd := hL _ below
    rw [map_sub, map_smul, smul_eq_mul] at bd
    change L p - t * w j < r at bd
    have hdiv : t*w j = -(|L p-r|+1) := by dsimp [t]; field_simp [hj.ne]
    rw [hdiv] at bd
    linarith [neg_abs_le (L p-r)]
  obtain ⟨x, hx, hscore⟩ := support a w nonneg r (by simpa only [data_coeffs L (e,f)] using hr)
  have hx' : x ∈ lowerHull K := ⟨x, hx, rfl, le_rfl⟩
  exact (not_lt_of_ge (hL x hx').le) ((data_coeffs L x).symm ▸ hscore)

end SynchronousBinary.Six
