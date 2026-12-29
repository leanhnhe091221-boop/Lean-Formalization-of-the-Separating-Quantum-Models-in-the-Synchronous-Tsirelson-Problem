import SynchronousBinary.Tsirelson.EmbeddingCertificate
import SynchronousBinary.Tsirelson.PentagonConsequences

/-! Both main conclusions follow from one restricted transfer. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson
open Weighted
open scoped ComplexOrder

theorem E.amplificationTest {m : ℕ} (h : E m)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1 = 1) (htr : ∀ a b, τ (a*b) = τ (b*a)) (hf : ∀ a, τ (star a*a) = 0 → a = 0)
    (hn : VonNeumannProjection.NormalOnPositive M τ) : AmplificationTest τ m := by
  intro k hk P hP
  obtain ⟨G,hG,hI,hC,V,θ,q,hu,ht,ha,hb,hc,hq⟩ := amplification_model M τ hτ htr hf hn k hk
  apply h
  refine ⟨⟨G,V,θ,hu,ht,ha,hb,hc,fun i => q.symm (P i),fun i => (hP i).map q.symm,?_⟩⟩
  intro i j
  apply congrArg Complex.re
  rw [← map_mul,div_eq_iff (by exact_mod_cast hk.ne' : (k : ℂ) ≠ 0),
    mul_comm,hq,q.apply_symm_apply]

theorem approximable_of_test {n : ℕ} {m : Moments (Fin n)} (r : NormalTracialRealization m)
    (h : AmplificationTest r.trace n) : MatrixApproximable m := by
  let P (i : Fin n) : Matrix (Fin 1) (Fin 1) r.algebra.toStarSubalgebra :=
    Matrix.diagonal fun _ => r.projections i
  have hp (i : Fin n) : IsStarProjection (P i) := by
    constructor
    · show P i * P i = P i
      simp only [P,Matrix.diagonal_mul_diagonal,(r.isProjection i).isIdempotentElem.eq]
    · show star (P i) = P i
      apply Matrix.ext
      intro j k
      fin_cases j; fin_cases k
      exact (r.isProjection i).isSelfAdjoint.star_eq
  convert h 1 (by decide) P hp using 1
  funext i j
  simp [P,r.moments]

theorem all_E_of_factor_tests (h : FactorFiveTests) (h5 : E 5) (n : ℕ) : E n := by
  rintro m ⟨r⟩
  exact approximable_of_test r (all_of_factor_tests r.algebra r.trace r.normalized r.cyclic
    r.faithful h (h5.amplificationTest r.algebra r.trace r.normalized r.cyclic r.faithful
      r.normal) n)

theorem no_five_of_factor_tests (h : FactorFiveTests) : ¬ E 5 :=
  fun e => not_E_six (all_E_of_factor_tests h e 6)
