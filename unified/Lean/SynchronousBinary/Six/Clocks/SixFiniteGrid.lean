import SynchronousBinary.Six.Pencils.SixPencilObstruction
import SynchronousBinary.Six.Analysis.SixTangentPencils

/-! A finite-test formulation of the pencil obstruction. On every fixed operator
norm ball, a finite integer grid of directions and powers already fails, with a
strict positive tolerance independent of the matrix size. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six
open MatrixAnalysis Polynomial Filter
open scoped Topology Polynomial ComplexOrder Matrix.Norms.L2Operator

private theorem nat_line {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
    (τ : A →ₗ[ℝ] ℝ) (σ : B →ₗ[ℝ] ℝ) (d c : A) (d' c' : B) (k : ℕ)
    (h : ∀ i : ℕ, τ ((d+i • c)^k) = σ ((d'+i • c')^k)) (s : ℝ) :
    τ ((d+s • c)^k) = σ ((d'+s • c')^k) := by
  let p := linearP d c ^ k
  let q := linearP d' c' ^ k
  have eqn : tracePoly τ p = tracePoly σ q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨i, rfl⟩
    simpa only [Set.mem_ofPred_eq, tracePoly_eval, p, q, map_pow, atReal_linearP,
      Nat.cast_smul_eq_nsmul] using h i
  simpa only [tracePoly_eval, p, q, map_pow, atReal_linearP] using
    congrArg (fun t : ℝ[X] => t.eval s) eqn

private theorem laws_of_grid {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
    (τ : A →ₗ[ℝ] ℝ) (σ : B →ₗ[ℝ] ℝ) (a b c : A) (a' b' c' : B)
    (h : ∀ i j k n : ℕ, τ ((i • a+j • b+k • c)^n) = σ ((i • a'+j • b'+k • c')^n)) :
    PencilLaws τ σ a b c a' b' c' := by
  intro u v s n
  have third (i j : ℕ) := nat_line τ σ (i • a+j • b) c (i • a'+j • b') c' n (h i j · n) s
  have second (i : ℕ) := nat_line τ σ (i • a+s • c) b (i • a'+s • c') b' n
    (fun j => by simpa only [add_right_comm (i • a), add_right_comm (i • a')] using third i j) v
  have first := nat_line τ σ (s • c+v • b) a (s • c'+v • b') a' n (fun i => by
    simpa only [add_comm (i • a) _, add_comm (i • a') _, add_assoc] using second i) u
  simpa only [add_comm (s • c) _, add_comm (s • c') _, add_comm _ (u • a),
    add_comm _ (u • a'), add_assoc] using first

/-- Matching one box in the integer grid by three matrices of common size with
uniform operator norm bound. The tolerance tends to zero as the box grows. -/
def MatrixGridFit {A : Type*} [Ring A] [Algebra ℝ A] (τ : A →ₗ[ℝ] ℝ) (a b c : A) (L : ℝ) (n : ℕ) : Prop :=
  ∃ (d : ℕ), 0 < d ∧ ∃ X Y Z : CMatrix d,
    IsSelfAdjoint X ∧ IsSelfAdjoint Y ∧ IsSelfAdjoint Z ∧
    matrixOpNorm X ≤ L ∧ matrixOpNorm Y ≤ L ∧ matrixOpNorm Z ≤ L ∧
    ∀ i ≤ n, ∀ j ≤ n, ∀ l ≤ n, ∀ k ≤ n,
      |(normalizedTrace ((i • X+j • Y+l • Z)^k)).re - τ ((i • a+j • b+l • c)^k)| < 1/((n:ℝ)+1)

theorem matrix_realizable_of_finite_grids {A : Type*} [Ring A] [Algebra ℝ A]
    (τ : A →ₗ[ℝ] ℝ) (a b c : A) (L : ℝ) (hL : 0 ≤ L) (h : ∀ n, MatrixGridFit τ a b c L n) :
    MatrixPencilRealizable τ a b c := by
  choose d hd X Y Z hx hy hz hX hY hZ ht using h
  let U := hyperfilter ℕ
  let F := (matrixFiniteEmbedding d hd U).comp (matrixQuotientStarAlgHom d (U : Filter ℕ))
  let Xb : BoundedMatrixSequence d := ⟨X, L, hL, hX⟩
  let Yb : BoundedMatrixSequence d := ⟨Y, L, hL, hY⟩
  let Zb : BoundedMatrixSequence d := ⟨Z, L, hL, hZ⟩
  have sx : IsSelfAdjoint Xb := Subtype.ext (funext fun i => (hx i).star_eq)
  have sy : IsSelfAdjoint Yb := Subtype.ext (funext fun i => (hy i).star_eq)
  have sz : IsSelfAdjoint Zb := Subtype.ext (funext fun i => (hz i).star_eq)
  refine ⟨d, hd, U, Nat.hyperfilter_le_atTop, F Xb, F Yb, F Zb, sx.map F, sy.map F, sz.map F,
    laws_of_grid _ _ _ _ _ _ _ _ ?_⟩
  intro i j l k
  let W := (i • Xb + j • Yb + l • Zb)^k
  have converge : Tendsto (fun n => (normalizedTrace (W.val n)).re) atTop
      (𝓝 (τ ((i • a+j • b+l • c)^k))) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
    refine ⟨max (max (max i j) (max l k)) N, fun n hn => ?_⟩
    exact (ht n i (by omega) j (by omega) l (by omega) k (by omega)).trans (hN n (by omega))
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp
    (matrixFinite_representative_trace_tendsto d hd U W)
  have eq' := tendsto_nhds_unique (converge.mono_left Nat.hyperfilter_le_atTop) hlim
  change _ = (matrixFiniteTrace d hd U ((i • F Xb + j • F Yb + l • F Zb)^k)).re
  have mapW : F W = (i • F Xb + j • F Yb + l • F Zb)^k := by simp [W]
  rw [← mapW]
  exact eq'

/-- An unconditional positive gap on a finite list for the obstructed triple,
even when the finite matrices need not have the source spectra. -/
theorem exists_obstructed_finite_grid : ∃ M : FiniteModel, ∃ a b c : M.algebra.toStarSubalgebra,
    0 ≤ a ∧ 0 ≤ b ∧ a*b = 0 ∧ (spectrum ℝ a).Finite ∧ (spectrum ℝ b).Finite ∧ IsStarProjection c ∧
    ∀ L : ℝ, 0 ≤ L → ∃ N, ¬ MatrixGridFit (realPartTrace M.trace.toLinearMap) a b c L N := by
  obtain ⟨M, a, b, c, ha, hb, hab, hs, ht, hc, h⟩ := exists_obstructed_pencil
  refine ⟨M, a, b, c, ha, hb, hab, hs, ht, hc, fun L hL => ?_⟩
  by_contra! hall
  exact h (matrix_realizable_of_finite_grids _ _ _ _ _ hL hall)

end SynchronousBinary.Six
