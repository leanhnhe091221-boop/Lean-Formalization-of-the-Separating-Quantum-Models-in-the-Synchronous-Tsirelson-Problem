import SynchronousBinary.Tsirelson.ContrastHessian
import SynchronousBinary.Tsirelson.PhysicalCurve

/-! Equations (13.1), (13.4) and (13.5) for the case-II physical block. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Matrix Response Filter Topology
open scoped Matrix.Norms.Frobenius
variable {n : ℕ}

theorem KPhys_symm (n : ℕ) (c : Edges) : (KPhys n c)ᵀ = KPhys n c := by
  have hd : (DPhys n)ᵀ = DPhys n := by simp [DPhys]
  simp only [KPhys,multiplier,transpose_sub,transpose_add,transpose_smul,transpose_mul,
    TPhys_symm,RPhys_symm,hd]
  rw [add_comm (RPhys n * TPhys n)]

/-- The traceless representative of the multiplier. -/
def KZero (n : ℕ) (c : Edges) : Mat (2*n+1) :=
  KPhys n c - (trace (KPhys n c) / Rigid.size n) • (1 : Mat (2*n+1))

theorem KZero_spec (n : ℕ) (c : Edges) :
    (KZero n c)ᵀ = KZero n c ∧ trace (KZero n c) = 0 := by
  constructor
  · simp [KZero,KPhys_symm]
  · simp only [KZero,trace_sub,trace_smul,smul_eq_mul,trace_one,Fintype.card_fin]
    change _ - _ * Rigid.size n = 0
    rw [div_mul_cancel₀ _ (Rigid.size_pos n).ne',sub_self]

theorem KZero_pair (c : Edges) (X : Mat (2*n+1)) (hx : trace X = 0) :
    trace (KZero n c * X) = trace (KPhys n c * X) := by
  rw [KZero,sub_mul,trace_sub,smul_mul_assoc,one_mul,trace_smul,hx,smul_zero,sub_zero]

/-- Actual derivatives along a section of the summation map. Restoring
the common six-edge coefficient adds the squared Hilbert–Schmidt norm term. -/
theorem symScore_derivs (c : Edges) (X : Mat (2*n+1)) (htr : trace X = 0)
    (hsym : Xᵀ = X) (hk : KPhys n c * X = X * KPhys n c)
    (s : ℝ → Fin 4 → Mat (2*n+1)) (h0 : s 0 = sPhys n)
    (hs : ∀ i, ContDiffAt ℝ 2 (fun t => s t i) 0)
    (hh : ∀ᶠ t in 𝓝 0, ∀ i, (s t i)ᵀ = s t i ∧ s t i * s t i = 1)
    (hx : ∀ᶠ t in 𝓝 0, ∑ i, s t i = bPhys n • 1 + t • X) :
    deriv (fun t => symScore c (s t)) 0 = trace (KPhys n c * X) ∧
    deriv (deriv (fun t => symScore c (s t))) 0 =
      mPhys n c X + meanCross c * trace (X*X) := by
  obtain ⟨v,a,hv,hv',ha,h₁,h₂⟩ := Contrast.symScore_jet c X s h0 hs hh hx
  have h := Contrast.hess_chain c X htr hsym hk hv hv'
  rw [ha,mul_zero,trace_zero,sub_zero] at h
  exact ⟨h₁,h₂.trans h⟩

end SynchronousBinary.Tsirelson.Band
