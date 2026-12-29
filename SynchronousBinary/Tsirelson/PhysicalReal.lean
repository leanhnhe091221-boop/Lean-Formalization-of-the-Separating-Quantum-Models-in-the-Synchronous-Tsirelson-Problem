import SynchronousBinary.Tsirelson.PhysicalKernel
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.Tuple.Reflection

/-! The physical tangent formulas for the actual two families of Lemma
7.1. Restricting the orbit generator to real matrices gives the skew
matrix needed in the equal-weight second variation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace SynchronousBinary.Tsirelson.Physical
open Matrix
variable {n : ℕ}

def realS (w : Rigid.Weights n) : Fin 4 → Rigid.Mat n :=
  ![w.first.S,w.first.T,w.second.S,w.second.T]

def realW (w : Rigid.Weights n) : Fin 4 → ℝ := ![w.u,w.v,w.w,w.z]

def cplx : Rigid.Mat n →ₐ[ℝ] Mat (Rigid.Site n) := (Algebra.ofId ℝ ℂ).mapMatrix

lemma cplx_apply (X : Rigid.Mat n) (i j) : cplx X i j = (X i j : ℂ) := rfl

lemma cplx_self (X : Rigid.Mat n) (hX : Xᵀ = X) : IsSelfAdjoint (cplx X) := by
  change star _ = _
  ext i j
  rw [star_eq_conjTranspose,conjTranspose_apply,cplx_apply,cplx_apply,
    show X j i = X i j from congrFun (congrFun hX i) j]
  simp

lemma cplx_trace (X : Rigid.Mat n) : (cplx X).trace = (X.trace : ℂ) := by
  simp [Matrix.trace,cplx_apply]

lemma realS_self (w : Rigid.Weights n) (i : Fin 4) : IsSelfAdjoint (realS w i) := by
  fin_cases i
  · exact w.first.S_selfAdjoint
  · exact w.first.T_selfAdjoint
  · exact w.second.S_selfAdjoint
  · exact w.second.T_selfAdjoint

lemma realS_sq (w : Rigid.Weights n) (i : Fin 4) : realS w i * realS w i = 1 := by
  fin_cases i
  · exact w.first.S_sq
  · exact w.first.T_sq
  · exact w.second.S_sq
  · exact w.second.T_sq

lemma realS_trace (w : Rigid.Weights n) (i : Fin 4) : (realS w i).trace ^ 2 = 1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := w.block_traces
  fin_cases i <;> simp [realS,h₁,h₂,h₃,h₄,w.unit_sign]

lemma realS_balance (w : Rigid.Weights n) :
    ∑ i, realW w i • realS w i = w.b • (1 : Rigid.Mat n) := by
  rw [Fin.sum_univ_four,add_assoc (_+_)]
  exact w.block_sum

def ofWeights (w : Rigid.Weights n) : Block (Rigid.Site n) where
  s i := cplx (realS w i)
  w := realW w
  b := w.b
  weights i := by
    fin_cases i
    · exact w.hu
    · exact w.hv
    · exact w.hw
    · exact w.hz
  self i := cplx_self _ (by simpa [IsSelfAdjoint,star_eq_conjTranspose] using realS_self w i)
  sq i := by rw [← map_mul,realS_sq,map_one]
  tr i := by rw [cplx_trace,← Complex.ofReal_pow,realS_trace,Complex.ofReal_one]
  balance := by
    simpa only [map_sum,map_smul,map_one] using congrArg cplx (realS_balance w)
  irreducible X h := w.scalar_commutant X (h 0) (h 1) (h 2) (h 3)

lemma orbit_real (w : Rigid.Weights n) (hu : w.u = 1) (hv : w.v = 1)
    (hw : w.w = 1) (hz : w.z = 1) (V : Fin 4 → Rigid.Mat n) (hV : ∀ i, (V i)ᵀ = V i)
    (ht : ∀ i, realS w i * V i + V i * realS w i = 0) (hs : ∑ i, V i = 0) :
    ∃ J : Rigid.Mat n, Jᵀ = -J ∧ ∀ i, V i = J * realS w i - realS w i * J := by
  let Y : Quad (Rigid.Site n) := fun i => cplx (V i)
  have hY (i : Fin 4) : IsSelfAdjoint (Y i) := cplx_self _ (hV i)
  have hθ (i : Fin 4) : (ofWeights w).s i * Y i + Y i * (ofWeights w).s i = 0 := by
    change cplx (realS w i) * cplx (V i) + cplx (V i) * cplx (realS w i) = 0
    rw [← map_mul,← map_mul,← map_add,ht,map_zero]
  have hσ : ∑ i, (ofWeights w).w i • Y i = 0 := by
    have he (i : Fin 4) : (ofWeights w).w i = 1 := by
      change realW w i = 1
      fin_cases i <;> simp [realW,hu,hv,hw,hz]
    simp only [he,one_smul,Y,← map_sum,hs,map_zero]
  let G := (ofWeights w).K Y
  have hG : star G = -G := (ofWeights w).star_K Y hY
  refine ⟨G.map Complex.re,?_,?_⟩
  · ext i j
    have he := congrFun (congrFun hG i) j
    rw [star_eq_conjTranspose,conjTranspose_apply,neg_apply] at he
    simpa using congrArg Complex.re he
  · intro i
    have he : cplx (V i) = G * cplx (realS w i) - cplx (realS w i) * G :=
      ((ofWeights w).orbit Y hθ hσ i).symm
    ext j k
    have h := congrArg Complex.re (congrFun (congrFun he j) k)
    simpa [cplx_apply,mul_apply] using h

end SynchronousBinary.Tsirelson.Physical
