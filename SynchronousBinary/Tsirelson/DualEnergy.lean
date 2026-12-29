import SynchronousBinary.Tsirelson.DualCycle
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Data.Fin.VecNotation

/-! §16.2. The inverse Laplacian and the dual inequality in a real vector
space with a nonnegative symmetric trace pairing. In tracial applications,
the vector space consists of self-adjoint elements and B(X,Y) = Re τ(XY).
No nondegeneracy or commutation of the variables is needed. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Dual

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
abbrev Pair (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] ℝ
variable (B : Pair V) {M : Coeff}

def score (K : Coeff) (X : Ix → V) : ℝ :=
  ∑ i, ∑ j, K i j * B (X i) (X j)

def cycle (X : Ix → V) : ℝ :=
  ∑ i, B (X i) (X (i+1))

def divergence (A : Ix → V) (i : Ix) : V := A i - A (i-1)

def grad (Y : Ix → V) (i : Ix) : V := Y i - Y (i+1)

def flux (p : Ix → ℝ) (Y : Ix → V) (i : Ix) : V :=
  (resistance p i)⁻¹ • grad Y i

def lap (p : Ix → ℝ) (Y : Ix → V) := divergence (flux p Y)

def energy (p : Ix → ℝ) (Y : Ix → V) : ℝ :=
  ∑ i, (resistance p i)⁻¹ * B (grad Y i) (grad Y i)

def scale (a : Ix → ℝ) (X : Ix → V) (i : Ix) : V := a i • X i

omit [Module ℝ V] in
theorem sum_divergence (A : Ix → V) : ∑ i, divergence A i = 0 := by
  have e := sum_shift (fun i => A (i-1))
  simp only [add_sub_cancel_right] at e
  simp only [divergence, Finset.sum_sub_distrib, ← e, sub_self]

omit [AddCommGroup V] [Module ℝ V] in
theorem parts (f : Ix → V → ℝ) (A : Ix → V) :
    ∑ i, (f i (A i) - f i (A (i-1))) = ∑ i, (f i (A i) - f (i+1) (A i)) := by
  have e := sum_shift (fun i => f i (A (i-1)))
  simp only [add_sub_cancel_right] at e
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, e]

theorem divergence_pair (A Y : Ix → V) :
    ∑ i, B (divergence A i) (Y i) = ∑ i, B (A i) (grad Y i) := by
  simp only [divergence, grad, map_sub, LinearMap.sub_apply]
  exact parts (fun i x => B x (Y i)) A

theorem score_pullback (K : Coeff) (A : Ix → V) :
    score B K (divergence A) = score B (diff K) A := by
  unfold score
  have hrow (i : Ix) : ∑ j, K i j * B (divergence A i) (divergence A j) =
      ∑ j, (K i j - K i (j+1)) * B (divergence A i) (A j) := by
    simp only [show ∀ j, B (divergence A i) (divergence A j) =
      B (divergence A i) (A j) - B (divergence A i) (A (j-1)) from
        fun j => map_sub _ _ _, mul_sub, sub_mul]
    exact parts (fun j x => K i j * B (divergence A i) x) A
  simp_rw [hrow]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => diff K i j * B (A i) (A j))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h := parts (fun i x => (K i j - K i (j+1)) * B x (A j)) A
  simp only [divergence, map_sub, LinearMap.sub_apply, mul_sub]
  rw [h]
  exact Finset.sum_congr rfl fun i _ => by unfold diff; ring

theorem score_diag (d : Ix → ℝ) (X : Ix → V) :
    score B (diag d) X = ∑ i, d i * B (X i) (X i) := by
  simp [score, diag, ite_mul]

theorem score_outer (p : Ix → ℝ) (A : Ix → V) :
    score B (fun i j => p i * p j) A =
      B (∑ i, p i • A i) (∑ j, p j • A j) := by
  simp only [score, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A centered primitive of a zero-sum tuple exists over any real module. -/
theorem centered_primitive {p : Ix → ℝ} (hp : ∀ i, 0 < p i)
    (Z : Ix → V) (hZ : ∑ i, Z i = 0) :
    ∃ A : Ix → V, divergence A = Z ∧ (∑ i, p i • A i) = 0 := by
  let X : Ix → V := ![Z 0, Z 0 + Z 1, Z 0 + Z 1 + Z 2, Z 0 + Z 1 + Z 2 + Z 3, 0]
  have h0 : Z 0 + Z 1 + Z 2 + Z 3 + Z 4 = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hZ
  have hx (i : Ix) : X i - X (i-1) = Z i := by
    fin_cases i
    · change Z 0 - 0 = Z 0
      simp
    · change Z 0 + Z 1 - Z 0 = Z 1
      abel
    · change Z 0 + Z 1 + Z 2 - (Z 0 + Z 1) = Z 2
      abel
    · change Z 0 + Z 1 + Z 2 + Z 3 - (Z 0 + Z 1 + Z 2) = Z 3
      abel
    · change 0 - (Z 0 + Z 1 + Z 2 + Z 3) = Z 4
      rw [sub_eq_iff_eq_add, add_comm, h0]
  let u := (∑ i, p i)⁻¹ • (∑ i, p i • X i)
  refine ⟨fun i => X i - u, funext fun i => ?_, ?_⟩
  · unfold divergence
    rw [sub_sub_sub_cancel_right, hx]
  · have hpos : 0 < ∑ i, p i := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [show (∑ i, p i) • u = ∑ i, p i • X i from smul_inv_smul₀ hpos.ne' _,
      sub_self]

theorem inverse_energy (D : CycleData M) (A : Ix → V) (hA : ∑ i, D.p i • A i = 0) :
    score B M (divergence A) - score B (diag D.d) (divergence A) =
      ∑ i, resistance D.p i * B (A i) (A i) := by
  rw [score_pullback, score_pullback]
  have h : score B (diff M) A - score B (diff (diag D.d)) A =
      score B (diag (resistance D.p)) A - score B (fun i j => D.p i * D.p j) A := by
    simp only [score, ← Finset.sum_sub_distrib, ← sub_mul, D.pullback]
  rw [h, score_outer, hA, map_zero, sub_zero, score_diag]

theorem flux_centered {p : Ix → ℝ} (hp : ∀ i, 0 < p i) (Y : Ix → V) :
    (∑ i, p i • flux p Y i) = 0 := by
  have hpos : 0 < ∑ i, p i := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have hc (i : Ix) : p i * (resistance p i)⁻¹ = (∑ i, p i)⁻¹ := by
    unfold resistance
    have hi := hp i
    field_simp
  simp only [flux, smul_smul, hc, ← Finset.smul_sum, grad, Finset.sum_sub_distrib,
    sum_shift, sub_self, smul_zero]

theorem lap_pair (p : Ix → ℝ) (Y : Ix → V) :
    ∑ i, B (lap p Y i) (Y i) = energy B p Y := by
  unfold lap
  rw [divergence_pair]
  simp only [flux, energy, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem lap_inverse_energy (D : CycleData M) (Y : Ix → V) :
    score B M (lap D.p Y) - score B (diag D.d) (lap D.p Y) = energy B D.p Y := by
  unfold lap
  rw [inverse_energy B D _ (flux_centered D.hp Y)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [flux, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hp := resistance_pos D.hp i
  field_simp

theorem square_bound (sym : ∀ x y, B x y = B y x) (pos : ∀ x, 0 ≤ B x x)
    (x y : V) {r : ℝ} (hr : 0 < r) :
    2 * B x y - r⁻¹ * B y y ≤ r * B x x := by
  have h := mul_nonneg hr.le (pos (x - r⁻¹ • y))
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, sym y x] at h
  field_simp at h ⊢
  linarith

/-- The dual bound uses exactly the componentwise pairings. -/
theorem inverse_lower_bound (D : CycleData M) (sym : ∀ x y, B x y = B y x)
    (pos : ∀ x, 0 ≤ B x x) (Z Y : Ix → V) (hZ : ∑ i, Z i = 0) :
    2 * (∑ i, B (Z i) (Y i)) - energy B D.p Y ≤
      score B M Z - score B (diag D.d) Z := by
  obtain ⟨A, rfl, hA⟩ := centered_primitive D.hp Z hZ
  rw [inverse_energy B D _ hA, divergence_pair, Finset.mul_sum, energy,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => square_bound B sym pos _ _ (resistance_pos D.hp i)

end SynchronousBinary.Tsirelson.Dual
