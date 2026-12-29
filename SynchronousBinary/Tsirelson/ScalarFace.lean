import SynchronousBinary.Tsirelson.ScalarExtract
import SynchronousBinary.Tsirelson.ScalarTraceComparison

/-! ## Exact classification of minimizing projections in a finite factor -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder VonNeumannFactor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem extract_from_column
    (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (one : τ 1 = 1)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (faith : ∀ a, τ (star a * a) = 0 → a = 0)
    (V : Option I → M.toStarSubalgebra) (B : M.toStarSubalgebra)
    (hB : IsStarProjection B) (c : I → ℝ) (hc : ∀ i, 0 < c i)
    (D η r : ℝ) (hD : 0 < D) (hη : 0 < η)
    [Fintype (Lower c D)] [Fintype (TopWord c D)]
    (hr : r * (Fintype.card (Lower c D) + η) = 1) (rp : 0 < r)
    (sX : (∑ i, X V i) = (1-r) • (1 : M.toStarSubalgebra))
    (sY : (∑ i, Y V i) = B)

    (eqn : (∑ i, c i * (τ (X V (some i))).re) =
      r^2 * ((∑ u : Lower c D, cost c u.val) + η * D))
    (polar : ∃ U : M.toStarSubalgebra, star U * U = 1 ∧ U * star U = 1 ∧ 0 ≤ V none * U) :
    ∃ F : Frame c D η M.toStarSubalgebra, F.p = 1 ∧ (τ F.e).re = r ∧ F.P r = blocks V := by
  let ρ := Complex.reCLM.toLinearMap.comp (τ.toLinearMap.restrictScalars ℝ)
  have unit : ρ 1 = 1 := by change (τ 1).re = 1; rw [one, Complex.one_re]
  have cyclic : ∀ a b, ρ (a*b) = ρ (b*a) := fun a b => congrArg Complex.re (cyc a b)
  have pos : ∀ a, 0 ≤ ρ (star a * a) :=
    fun a => (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg a))).1
  have faithful : ∀ a, ρ (star a * a) = 0 → a = 0 :=
    fun a h => faith a (Complex.ext h
      (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg a))).2.symm)
  obtain ⟨U, _, u, ho⟩ := polar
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
  have exact_cost : (∑ i, c i * ρ (X W i)) =
      r^2 * ((∑ u : Lower c D, cost c u.val) + η * D) := by
    simp only [eq]
    exact eqn
  obtain ⟨F,p,ef,col⟩ := extract_column ρ unit cyclic pos faithful (vonNeumann_supports M τ cyc)
    W o E ho proj.one_sub hc hD hη hr rp tx ty exact_cost
  exact ⟨F,p,ef,by rw [Frame.P,col,blockeq]⟩

/-- Equality case of Lemma 8.1. Every minimizer admits a word frame in the
original algebra. Its boundary projection is `F.Q`, in the corner of `F.e`. -/
theorem extract_projection
    (M : VonNeumannAlgebra H) (factor : IsFactor M)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (one : τ 1 = 1)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (faith : ∀ a, τ (star a * a) = 0 → a = 0)
    (c : I → ℝ) (hc : ∀ i, 0 < c i) (D η r : ℝ) (hD : 0 < D) (hη : 0 < η)
    [Fintype (Lower c D)] [Fintype (TopWord c D)]
    (hr : r * (Fintype.card (Lower c D) + η) = 1) (rp : 0 < r)
    (P : Matrix (Option I) (Option I) M.toStarSubalgebra) (p : IsStarProjection P)
    (partialTrace : (∑ j, P j j) = (1-r) • (1 : M.toStarSubalgebra))
    (eqn : (∑ i, c i * (τ (P (some i) (some i))).re) =
      r^2 * ((∑ u : Lower c D, cost c u.val) + η * D)) :
    ∃ F : Frame c D η M.toStarSubalgebra, F.p = 1 ∧ (τ F.e).re = r ∧ F.P r = P := by
  obtain ⟨V,hV,proj,sx⟩ := column_of_projection M factor τ one cyc P p (1-r)
    (by linarith) partialTrace none
  rw [← hV] at eqn ⊢
  exact extract_from_column M τ one cyc faith V _ proj c hc D η r hD hη hr rp sx rfl eqn
    (polar_unitary M factor τ cyc faith (V none))

end SynchronousBinary.Tsirelson.ScalarTrace
