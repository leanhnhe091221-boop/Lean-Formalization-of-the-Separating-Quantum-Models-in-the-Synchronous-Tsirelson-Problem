import SynchronousBinary.Tsirelson.ScalarTraceBound
import SynchronousBinary.FactorProjectionEquivalence

/-! ## Polar coordinates of a column in a finite factor
Extending the polar part by equivalence of its two defects makes the
zero-cost label positive. The right unitary leaves every block unchanged. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder VonNeumannFactor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Polar decomposition with a unitary right change of coordinates,
including operators with nontrivial kernel. -/
theorem polar_unitary (M : VonNeumannAlgebra H) (factor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (faith : ∀ a, τ (star a * a) = 0 → a = 0) (o : M.toStarSubalgebra) :
    ∃ U : M.toStarSubalgebra, star U * U = 1 ∧ U * star U = 1 ∧ 0 ≤ o * U := by
  obtain ⟨V, hV, hi, hf, ht⟩ := polar_supported M (star o)
  let v : PartialIsometry M := ⟨V, by rw [hi, ht]⟩
  have htrace : τ (1 - v.final) = τ (1 - v.initial) := by
    rw [map_sub, map_sub]
    exact congrArg (fun x => τ 1 - x) (cyc V (star V))
  obtain ⟨B, hBi, hBf, hBt⟩ := equal_trace_projection_equivalence M factor τ cyc faith
    _ _ v.final_projection.one_sub v.initial_projection.one_sub htrace
  let b : PartialIsometry M := ⟨B, hBt⟩
  have bi : b.initial = 1 - v.initial := hBi
  have bf : b.final = 1 - v.final := hBf
  obtain ⟨u, _, ui, uf, vle⟩ := PartialIsometry.orthogonal_add v b
    (by rw [bi, v.initial_projection.mul_one_sub_self])
    (by rw [bf, v.final_projection.mul_one_sub_self])
  rw [bi, add_comm, sub_add_cancel] at ui
  rw [bf, add_comm, sub_add_cancel] at uf
  refine ⟨u.val, ui, uf, ?_⟩
  have supp : v.initial * CFC.abs (star o) = CFC.abs (star o) := by
    change star V * V * CFC.abs (star o) = _
    rw [hi, ← support_abs M (star o), support_mul]
  have hu : u.val * CFC.abs (star o) = star o := by
    calc
      _ = u.val * (v.initial * CFC.abs (star o)) := by rw [supp]
      _ = v.val * CFC.abs (star o) := by rw [← mul_assoc, vle.2]
      _ = _ := hV
  have hs : CFC.abs (star o) * star u.val = o := by
    simpa only [star_mul, (CFC.abs_nonneg (star o)).isSelfAdjoint.star_eq, star_star]
      using congrArg star hu
  have eq : o * u.val = CFC.abs (star o) := by
    calc
      _ = CFC.abs (star o) * star u.val * u.val := by rw [hs]
      _ = _ := by rw [mul_assoc, show star u.val * u.val = 1 from ui, mul_one]
  rw [eq]
  exact CFC.abs_nonneg _

section Rotate
variable {A I : Type*} [Ring A] [StarRing A]
def rotate (V : I → A) (U : A) (i : I) := V i * U

lemma rotate_pair (V : I → A) (U : A) (hu : U * star U = 1) (i j : I) :
    blocks (rotate V U) i j = blocks V i j := by
  unfold blocks rotate
  rw [star_mul, ← mul_assoc, mul_assoc (V i), hu, mul_one]

lemma rotate_initial [Fintype I] (V : I → A) (U B : A)
    (hu : U * star U = 1) (hB : IsStarProjection B) (h : ∑ i, Y V i = B) :
    IsStarProjection (star U * B * U) ∧
      (∑ i, Y (rotate V U) i) = star U * B * U := by
  constructor
  · constructor
    · change star U * B * U * (star U * B * U) = star U * B * U
      calc
        _ = star U * B * (U * star U) * B * U := by simp only [mul_assoc]
        _ = _ := by rw [hu, mul_one, mul_assoc (star U), hB.isIdempotentElem.eq]
    · change star (star U * B * U) = _
      rw [star_mul, star_mul, star_star, hB.isSelfAdjoint.star_eq, mul_assoc]
  · rw [← h, Finset.mul_sum, Finset.sum_mul]
    simp only [Y, rotate, star_mul, mul_assoc]

end Rotate


/-- Lemma 8.1 for a column in an actual finite factor. Only the two
sum equations and projection of the initial corner are required. -/
theorem factor_column_bound {I : Type*} [Fintype I] [DecidableEq I]
    (M : VonNeumannAlgebra H) (factor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (one : τ 1 = 1)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (faith : ∀ a, τ (star a * a) = 0 → a = 0)
    (V : Option I → M.toStarSubalgebra) (B : M.toStarSubalgebra)
    (hB : IsStarProjection B) (c : I → ℝ) (hc : ∀ i, 0 < c i)
    (D η r : ℝ) (hD : 0 < D) [Fintype (Lower c D)]
    (hr : r * (Fintype.card (Lower c D) + η) = 1) (rp : 0 < r)
    (sX : (∑ i, X V i) = (1-r) • (1 : M.toStarSubalgebra))
    (sY : (∑ i, Y V i) = B) :
    let target := r^2 * ((∑ u : Lower c D, cost c u.val) + η * D)
    target ≤ (∑ i, c i * (τ (X V (some i))).re) ∧
    ((∑ i, c i * (τ (X V (some i))).re) = target →
      ∃ L : M.toStarSubalgebra, IsSelfAdjoint L ∧
      Commute (Matrix.diagonal (fun i => withRoot 0 c i • (1 : M.toStarSubalgebra) + L))
        (blocks V)) := by
  intro target
  let ρ := Complex.reCLM.toLinearMap.comp (τ.toLinearMap.restrictScalars ℝ)
  have unit : ρ 1 = 1 := by change (τ 1).re = 1; rw [one, Complex.one_re]
  have cyclic : ∀ a b, ρ (a*b) = ρ (b*a) := fun a b => congrArg Complex.re (cyc a b)
  have pos : ∀ a, 0 ≤ ρ (star a * a) :=
    fun a => (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg a))).1
  have faithful : ∀ a, ρ (star a * a) = 0 → a = 0 :=
    fun a h => faith a (Complex.ext h
      (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg a))).2.symm)
  obtain ⟨U, _, u, ho⟩ := polar_unitary M factor τ cyc faith (V none)
  let W := fun i => rotate V U (some i)
  let o := rotate V U none
  let E := 1 - star U * B * U
  obtain ⟨proj, sum⟩ := rotate_initial V U B u hB sY
  have same : ∀ i, X (rotate V U) i = X V i := fun i => rotate_pair V U u i i
  have tx : o * star o + (∑ i, X W i) = (1-r) • (1 : M.toStarSubalgebra) := by
    change X (rotate V U) none + (∑ i, X (rotate V U) (some i)) = _
    rw [← Fintype.sum_option]
    simp only [same, sX]
  have ty : star o * o + (∑ i, Y W i) = 1 - E := by
    change Y (rotate V U) none + (∑ i, Y (rotate V U) (some i)) = _
    rw [← Fintype.sum_option, sum, show 1 - E = star U * B * U from sub_sub_cancel _ _]
  have rot : withRoot o W = rotate V U := by funext i; cases i <;> rfl
  have blockeq : blocks (withRoot o W) = blocks V := by
    rw [rot]
    apply Matrix.ext
    intro i j
    exact rotate_pair V U u i j
  have eq : ∀ i, X W i = X V (some i) := fun i => same _
  have conclusion := column_bound ρ unit cyclic pos faithful (vonNeumann_supports M τ cyc)
    W o E ho proj.one_sub c hc D η r hD hr rp tx ty
  simp only [eq, blockeq] at conclusion
  exact conclusion

end SynchronousBinary.Tsirelson.ScalarTrace
