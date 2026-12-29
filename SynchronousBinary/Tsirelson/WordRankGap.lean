import SynchronousBinary.Tsirelson.WordRankReal
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Data.Matrix.Basic

/-! Passage from the trace Jacobian to the gap Jacobian in dimension nine.
The test point need not be a self-adjoint model, so the labeled roots and
their derivatives are complex. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.RankCheck
open Matrix Filter
open scoped Topology
abbrev Gaps := Fin 8 → ℂ
abbrev Eigenvalues := Site → ℂ
abbrev CM := Matrix Site Site ℂ

def gaps (e : Eigenvalues) : Gaps := fun k => e k.succ - e 0
def coeff (k : Fin 8) (a : Site) : ℂ := (if k.succ = a then 1 else 0) - 1/9
def root (z : Gaps) (a : Site) : ℂ := ∑ k, z k * coeff k a
def powerSum (z : Gaps) (j : Fin 8) : ℂ := ∑ a, root z a ^ (j.val+2)

theorem root_eq (e : Eigenvalues) (he : ∑ i, e i = 0) (a : Site) :
    root (gaps e) a = e a := by
  rw [Fin.sum_univ_succ] at he
  simp only [root, gaps, coeff, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hz : ∑ k : Fin 8, (e k.succ - e 0) = -9 * e 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linear_combination he
  rw [← Finset.sum_sub_distrib, hz]
  cases a using Fin.cases with
  | zero => simp; ring
  | succ k =>
    simp only [Fin.succ_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring

theorem centered_trace (p : RealParams) : (realCentered p).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, realCentered, Matrix.of_apply, if_true,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem conjugate_power (U : CMˣ) (A : CM) (n : ℕ) :
    ((↑U:CM) * A * (↑U⁻¹:CM)) ^ n = (↑U:CM) * A^n * (↑U⁻¹:CM) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (↑U⁻¹:CM) (↑U:CM), Units.inv_mul,
      Matrix.one_mul]

theorem spectral_moment (p : RealParams) (e : Eigenvalues)
    (h : ∃ U : CMˣ, (realCentered p).map Complex.ofRealHom =
      (↑U:CM) * Matrix.diagonal e * (↑U⁻¹:CM)) (j : Fin 8) :
    (realMoment p j : ℂ) = powerSum (gaps e) j := by
  obtain ⟨U,hU⟩ := h
  have he : ∑ a, e a = 0 := by
    have h0 := congrArg Complex.ofRealHom (centered_trace p)
    rw [AddMonoidHom.map_trace, hU, Matrix.trace_units_conj, Matrix.trace_diagonal,
      map_zero] at h0
    exact h0
  change Complex.ofRealHom _ = _
  rw [realMoment, AddMonoidHom.map_trace, Matrix.map_pow, hU, conjugate_power,
    Matrix.trace_units_conj, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp only [powerSum, root_eq e he, Pi.pow_apply]

def powerJacobian (z : Gaps) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun k j => ∑ a, ((j.val+2:ℕ):ℂ) * root z a ^ (j.val+1) * coeff k a

theorem power_derivative (g : ℝ → Gaps) (d : Gaps)
    (hg : ∀ k, HasDerivAt (fun t => g t k) (d k) 0) (j : Fin 8) :
    HasDerivAt (fun t => powerSum (g t) j)
      (∑ k, d k * powerJacobian (g 0) k j) 0 := by
  have hr (a : Site) : HasDerivAt (fun t => root (g t) a)
      (∑ k, d k * coeff k a) 0 :=
    HasDerivAt.fun_sum (fun k _ => (hg k).mul_const (coeff k a))
  have hp : HasDerivAt (fun t => powerSum (g t) j)
      (∑ a, ((j.val+2:ℕ):ℂ) * root (g 0) a ^ (j.val+1) * (∑ k, d k * coeff k a)) 0 :=
    HasDerivAt.fun_sum (fun a _ => (hr a).fun_pow (j.val+2))
  convert hp using 1
  simp only [powerJacobian, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring

/-- For any differentiable labeling of the nine eigenvalues near the
test point, the Jacobian of the eight gaps is nonsingular. -/
theorem gap_rank (e : Fin 8 → ℝ → Eigenvalues)
    (common : ∀ i, e i 0 = e 0 0)
    (D : Matrix (Fin 8) (Fin 8) ℂ)
    (hd : ∀ i k, HasDerivAt (fun t => gaps (e i t) k) (D i k) 0)
    (hs : ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), ∃ U : CMˣ, (realCentered (axis i t)).map Complex.ofRealHom =
      (↑U:CM) * Matrix.diagonal (e i t) * (↑U⁻¹:CM)) :
    D.det ≠ 0 := by
  have hmat : Complex.ofRealHom.mapMatrix realJacobian =
      D * powerJacobian (gaps (e 0 0)) := by
    ext i j
    change Complex.ofReal (deriv (fun t => realMoment (axis i t) j) 0) =
      (D * powerJacobian (gaps (e 0 0))) i j
    obtain ⟨_,d,_,h,_,_⟩ := moment_jet i j
    rw [h.deriv, Matrix.mul_apply]
    have hg := power_derivative (fun t => gaps (e i t)) (D i) (hd i) j
    rw [common i] at hg
    exact h.ofReal_comp.unique (hg.congr_of_eventuallyEq
      ((hs i).mono fun t ht => spectral_moment _ _ ht j))
  intro hz
  have he := congrArg Matrix.det hmat
  rw [← RingHom.map_det, Matrix.det_mul, hz, zero_mul] at he
  exact real_jacobian_nonsingular (Complex.ofReal_eq_zero.mp he)

end SynchronousBinary.Tsirelson.Word.RankCheck
