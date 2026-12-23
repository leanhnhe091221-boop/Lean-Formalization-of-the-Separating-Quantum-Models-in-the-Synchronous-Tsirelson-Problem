import SynchronousBinary.Four.Growth.GrowthDensityModels
import SynchronousBinary.Eight.Kernels.WeightedDensityObjective
import SynchronousBinary.Matrix.Spectral.MatrixMomentConvexity
import Mathlib.Analysis.LocallyConvex.Separation

/-! Subexponential growth forces the specified tracial projection moments into the matrix closure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
variable {N : ℕ}
open MatrixAnalysis FourWordSpan Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

lemma linear_functional_momentObjective (f : Moments (Fin N) →L[ℝ] ℝ) :
    ∃ c : Fin N → Fin N → ℝ, ∀ m : Moments (Fin N), f m=momentObjective c m := by
  let E (i j : Fin N) : Moments (Fin N) := Pi.single i (Pi.single j 1)
  refine ⟨fun i j => f (E i j),fun m => ?_⟩
  have hm : m=∑ i : Fin N, ∑ j : Fin N, m i j • E i j := by
    ext i j
    simp only [E,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    simp [ite_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [hm]
  simp only [map_sum,map_smul,smul_eq_mul,momentObjective,mul_comm]

lemma bound_of_vanishing_density_error (a r C : ℝ)
    (h : ∀ ε : ℝ, 0<ε → ∀ t : ℝ, 0<t →
      a ≤ r+C*(ε+2*Real.sqrt ε+t+(N:ℝ)*Real.sqrt (8*ε)/t)) : a ≤ r := by
  have hfixed (t : ℝ) (ht : 0<t) : a ≤ r+C*t := by
    have hf : Continuous (fun ε : ℝ => r+C*(ε+2*Real.sqrt ε+t+(N:ℝ)*Real.sqrt (8*ε)/t)) := by fun_prop
    have hh := ge_of_tendsto' ((hf.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)))
      (fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity) t ht)
    simpa using hh
  have hf : Continuous (fun t : ℝ => r+C*t) := by fun_prop
  have hh := ge_of_tendsto' ((hf.tendsto 0).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)))
    (fun n : ℕ => hfixed (1/((n:ℝ)+1)) (by positivity))
  simpa using hh

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem subexponential_trace_matrixApproximable
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (hfaith : ∀ a, τ (star a*a)=0 → a=0)
    (P : Fin N → A) (hP : ∀ i, IsStarProjection (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (wordSpace (K:=ℂ) P n):ℝ)^((1:ℝ)/n))
      atTop (𝓝 1)) : MatrixApproximable (fun i j => (τ (P i*P j)).re) := by
  let m : Moments (Fin N) := fun i j => (τ (P i*P j)).re
  by_contra hnot
  obtain ⟨f,r,hr,hsep⟩ := geometric_hahn_banach_closed_point
    (matrixApproximable_convex (ι:=Fin N)) matrixApproximable_isClosed hnot
  obtain ⟨c,hc⟩ := linear_functional_momentObjective f
  have hb : ∀ x : Moments (Fin N), MatrixRealizable x → momentObjective c x ≤ r := by
    intro x hx
    rw [← hc]
    exact (hr x (matrixRealizable_approximable x hx)).le
  have hle : momentObjective c m ≤ r := by
    apply bound_of_vanishing_density_error (N := N) _ r (coefficientMass c)
    intro ε hε t ht
    obtain ⟨d,hd,J,hJ,w,M,D,hw,hw1,hM,hD,hn,htrace,he,hcomm⟩ :=
      exists_almost_central_density_model τ hτ htr hfaith P hP hg ε hε
    have hupper := weighted_density_objective_le c r hb w hw hw1 M hM D
      (fun k => (hD k).isSelfAdjoint.isHermitian) hn ε hε hcomm t ht
    have herr := momentObjective_error_le c m
      (fun i j => ∑ k, w k*(M i*M j*(D k*D k)).trace.re) (ε+2*Real.sqrt ε)
      (fun i j => by simpa only [m,Option.elim'_some,abs_sub_comm] using (he (some i) (some j)).le)
    have hh := (le_abs_self _).trans herr
    nlinarith
  rw [← hc m] at hle
  exact (not_lt_of_ge hle) hsep

end SynchronousBinary.GrowthAnalysis
