import SynchronousBinary.Tsirelson.RigidHilbert
import SynchronousBinary.Tsirelson.RigidPhysicalBase
import SynchronousBinary.Tsirelson.RigidTraceFinal

/-! ## Rigid quadruples, Lemmas 7.1 and 7.3

The odd dimension is `2*n+1`. The ordinary real matrices are the two pairs
`p.first` and `p.second`. For case I, the deleted hyperplanes are the zeros
of `affine n a` for `a ∈ exceptional n`, with nonzero normals by
`proper_exception`. Their complement is dense by `avoids_dense`.

The operator-norm argument uses a norm reduced product. The trace 2-norm
argument works modulo a linear error bound, exploiting the alternating
translation of the pair sums algebraically. The latter proof also controls
all physical observables by `LinearRepair.physical_bound`.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open Filter
open scoped Topology
universe u
variable {n : ℕ}

structure Rigidity (p : Weights n) : Prop where
  firstS : Symmetry p.first.S
  firstT : Symmetry p.first.T
  secondS : Symmetry p.second.S
  secondT : Symmetry p.second.T
  relation : (p.u • p.first.S + p.v • p.first.T) + (p.w • p.second.S + p.z • p.second.T) =
    p.b • (1 : Mat n)
  traces : p.first.S.trace = 1 ∧ p.first.T.trace = 1 ∧ p.second.S.trace = 1 ∧
    p.second.T.trace = p.sign
  irreducible : Irred (canonical p.first.S) (canonical p.first.T)
    (canonical p.second.S) (canonical p.second.T)
  unique : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (S T U V : Op H), IsSelfAdjoint S → IsSelfAdjoint T →
    IsSelfAdjoint U → IsSelfAdjoint V → S*S=1 → T*T=1 → U*U=1 → V*V=1 →
    Defect p S T U V = 0 → Irred S T U V → Module.finrank ℂ H = 2*n+1 ∧
    ∃ e : H ≃ₗᵢ[ℂ] Space n, ∀ x,
      e (S x) = canonical p.first.S (e x) ∧ e (T x) = canonical p.first.T (e x) ∧
      e (U x) = canonical p.second.S (e x) ∧ e (V x) = canonical p.second.T (e x)
  amplification : Exact.{u} p
  stable : Stable.{u} p
  uniform : ∀ (q : ℕ → Weights n), Converges q p → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
    ∀ (B : Type u) [CStarAlgebra B] [Nontrivial B] (S T U V : B),
      IsSelfAdjoint S → IsSelfAdjoint T → IsSelfAdjoint U → IsSelfAdjoint V →
      S*S = 1 → T*T = 1 → U*U = 1 → V*V = 1 → ‖Defect (q k) S T U V‖ < δ →
      Near (q k) ε S T U V

theorem rigidity_of_exact (p : Weights n) (h : Exact.{u} p) : Rigidity.{u} p := by
  refine ⟨⟨p.first.S_selfAdjoint,p.first.S_sq⟩,⟨p.first.T_selfAdjoint,p.first.T_sq⟩,
    ⟨p.second.S_selfAdjoint,p.second.S_sq⟩,⟨p.second.T_selfAdjoint,p.second.T_sq⟩,
    p.block_sum,p.block_traces,canonical_irred p,?_,h,stable_of_exact p h,fun _ => moving_stability h⟩
  intro H _ _ _ _ S T U V
  exact irreducible_unique p h

/-- In the equal-weight case and in the generic region near equal weights,
every exact representation is an amplification of the indicated block.
The same conclusion holds approximately in operator norm. -/
theorem lemma_7_1 (n : ℕ) :
    Rigidity.{u} (caseII n) ∧
    ∀ᶠ t : Params in 𝓝 1, Avoids n t → ∃ p : Weights n, p.u = 1 ∧ p.v = t 0 ∧
      p.w = t 1 ∧ p.z = t 2 ∧ p.b = slope n t ∧ p.sign = -1 ∧ Rigidity.{u} p := by
  refine ⟨rigidity_of_exact _ (exact_equal n),?_⟩
  filter_upwards [caseI_parameters n] with t ht h
  obtain ⟨p,h₁,h₂,h₃,h₄,h₅,h₆,hp⟩ := ht h
  exact ⟨p,h₁,h₂,h₃,h₄,h₅,h₆,rigidity_of_exact p (exact_of_admissible p hp)⟩

open LinearRepair VonNeumannOrder VonNeumannProjection VonNeumannFactor MatrixAnalysis
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- The same trace 2-norm bound works for every matrix multiplicity and
every diffuse finite factor with its normalized faithful normal trace. -/
theorem lemma_7_3 (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ d : ℕ, 0 < d → 2*n+1 ∣ d →
      ∃ F : Site n → Site n → CMatrix d, Rigid.MatrixUnits F ∧
        ∀ p q r s : CMatrix d, IsStarProjection p → IsStarProjection q →
          IsStarProjection r → IsStarProjection s →
          ∃ u : CMatrix d, star u*u=1 ∧ u*star u=1 ∧
            matrixDistance F p q r s u ≤ C * hsNorm (p+q+r+s-(2+2/size n) • (1:CMatrix d))) ∧
      (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (M : VonNeumannAlgebra H), IsFactor M →
      ∀ τ : M.toStarSubalgebra →ₚ[ℂ] ℂ, (∀ a b, τ (a*b)=τ (b*a)) →
      (∀ a, τ (star a*a)=0 → a=0) → Diffuse M → NormalOnProjections M τ → τ 1=1 →
      ∃ F : Site n → Site n → M.toStarSubalgebra, Rigid.MatrixUnits F ∧
        ∀ p q r s : M.toStarSubalgebra, IsStarProjection p → IsStarProjection q →
          IsStarProjection r → IsStarProjection s →
          ∃ u : M.toStarSubalgebra, star u*u=1 ∧ u*star u=1 ∧
            distance τ F p q r s u ≤ C * η n τ p q r s) := by
  obtain ⟨C,hC,h⟩ := matrix_stability n
  obtain ⟨D,hD,k⟩ := diffuse_stability.{u} n
  refine ⟨C+D+1,by positivity,?_,?_⟩
  · intro d hd he
    obtain ⟨F,hF,hb⟩ := h d hd he
    refine ⟨F,hF,?_⟩
    intro p q r s hp hq hr hs
    obtain ⟨u,hu,hv,hh⟩ := hb p q r s hp hq hr hs
    exact ⟨u,hu,hv,hh.trans (mul_le_mul_of_nonneg_right (by linarith) (hsNorm_nonneg _))⟩
  · intro H _ _ _ M hf τ ht ha hd hn ho
    obtain ⟨F,hF,hb⟩ := k H M hf τ ht ha hd hn ho
    refine ⟨F,hF,?_⟩
    intro p q r s hp hq hr hs
    obtain ⟨u,hu,hv,hh⟩ := hb p q r s hp hq hr hs
    exact ⟨u,hu,hv,hh.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩

end SynchronousBinary.Tsirelson.Rigid
