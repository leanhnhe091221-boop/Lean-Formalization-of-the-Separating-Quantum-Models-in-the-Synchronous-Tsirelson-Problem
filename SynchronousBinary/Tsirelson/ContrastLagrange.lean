import SynchronousBinary.Tsirelson.ContrastCurve
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Uniqueness of the physical multiplier and independence of the
acceleration for general twice differentiable realizing curves. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Matrix Response Filter Topology
open scoped Matrix.Norms.Frobenius
variable {n : ℕ}

/-- Every symmetric traceless velocity is achieved by a tangent vector. -/
theorem tangent_lift (X : Mat (2*n+1)) (htr : trace X = 0) (hsym : Xᵀ = X) :
    ∃ v : Fin 4 → Mat (2*n+1), (∀ i, (v i)ᵀ = v i) ∧
      (∀ i, Contrast.anti (sPhys n i) (v i) = 0) ∧ ∑ i, v i = X := by
  obtain ⟨v,_,hv,hp,hq,_⟩ := Contrast.lift_chain X htr hsym
  refine ⟨v,hv.1,hv.2.1,?_⟩
  rw [Fin.sum_univ_four,add_assoc (v 0+v 1),hp,hq]
  exact (chain_decomp xPhys (xPhys_injective n) X).symm

/-- The stationarity equation on all tangent vectors characterizes the
multiplier after imposing zero trace. -/
theorem KZero_unique (c : Edges) (K : Mat (2*n+1))
    (hs : Kᵀ = K) (ht : trace K = 0)
    (hK : ∀ v : Fin 4 → Mat (2*n+1), (∀ i, (v i)ᵀ = v i) →
      (∀ i, Contrast.anti (sPhys n i) (v i) = 0) →
      Contrast.diff c (DPhys n) (BPhys n) (TPhys n) (RPhys n)
        (v 0+v 1) (v 2+v 3) (v 0-v 1) (v 2-v 3) = trace (K * ∑ i, v i)) :
    K = KZero n c := by
  let Y := K - KZero n c
  have hy : Yᵀ = Y := by unfold Y; rw [transpose_sub,hs,(KZero_spec n c).1]
  have htr : trace Y = 0 := by unfold Y; rw [trace_sub,ht,(KZero_spec n c).2,sub_zero]
  obtain ⟨v,hv,ha,hz⟩ := tangent_lift Y htr hy
  have h := hK v hv ha
  rw [Contrast.phys_diff c v ha,hz,← KZero_pair c Y htr] at h
  have hu : trace (Yᴴ * Y) = 0 := by
    have hs' : Yᴴ = Y := by simpa using hy
    rw [hs']
    change trace ((K - KZero n c)*Y) = 0
    rw [sub_mul,trace_sub,h,sub_self]
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp hu)

/-- Equation (13.1) along a general curve. Only the derivative of the
summation map is prescribed. The total acceleration cancels exactly. -/
theorem symScore_lagrange (c : Edges) (X : Mat (2*n+1)) (htr : trace X = 0)
    (hsym : Xᵀ = X) (hk : KPhys n c * X = X * KPhys n c)
    (s : ℝ → Fin 4 → Mat (2*n+1)) (h0 : s 0 = sPhys n)
    (hs : ∀ i, ContDiffAt ℝ 2 (fun t => s t i) 0)
    (hh : ∀ᶠ t in 𝓝 0, ∀ i, (s t i)ᵀ = s t i ∧ s t i * s t i = 1)
    (hx : HasDerivAt (fun t => ∑ i, s t i) X 0) :
    HasDerivAt (deriv (fun t => symScore c (s t) - trace (KPhys n c * ∑ i, s t i)))
      (mPhys n c X + meanCross c * trace (X*X)) 0 := by
  obtain ⟨v,a,hv,hv',ha,_,h₂⟩ := Contrast.symScore_jet_general c X s h0 hs hh hx
  let L := (Matrix.traceLinearMap (Fin (2*n+1)) ℝ ℝ).toContinuousLinearMap
  have hm {f : ℝ → Mat (2*n+1)} {W : Mat (2*n+1)} {x : ℝ} (h : HasDerivAt f W x) :
      HasDerivAt (fun t => trace (KPhys n c * f t)) (trace (KPhys n c * W)) x :=
    L.hasFDerivAt.comp_hasDerivAt x (h.const_mul _)
  rw [← Contrast.hess_chain c X htr hsym hk hv hv']
  apply (h₂.sub (hm ha)).congr_of_eventuallyEq
  have ht : ∀ᶠ t in 𝓝 0, ∀ i, DifferentiableAt ℝ (fun u => s u i) t := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [(hs i).eventually (by simp)] with t h
    exact h.differentiableAt (by norm_num)
  filter_upwards [ht] with t ht
  have hf (i j : Fin 4) : DifferentiableAt ℝ (fun u => trace (s u i * s u j)) t :=
    L.differentiableAt.comp t ((ht i).mul (ht j))
  have hscore : DifferentiableAt ℝ (fun u => symScore c (s u)) t := by
    unfold symScore
    exact ((((((hf 0 1).const_mul _).add ((hf 0 2).const_mul _)).add
      ((hf 0 3).const_mul _)).add ((hf 1 2).const_mul _)).add
      ((hf 1 3).const_mul _)).add ((hf 2 3).const_mul _)
  have hsum : DifferentiableAt ℝ (fun u => ∑ i, s u i) t :=
    (HasDerivAt.fun_sum fun i _ => (ht i).hasDerivAt).differentiableAt
  exact (hscore.hasDerivAt.sub (hm hsum.hasDerivAt)).deriv

end SynchronousBinary.Tsirelson.Band
