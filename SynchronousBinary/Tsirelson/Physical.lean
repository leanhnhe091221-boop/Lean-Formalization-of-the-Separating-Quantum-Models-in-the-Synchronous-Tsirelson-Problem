import SynchronousBinary.Tsirelson.Rigid
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.NoncommRing

/-! §7.1. The complexified physical differential of the weighted sum.
The inverse of a sum of double commutators gives explicit generators and
their adjoints for the bilinear trace pairing. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace SynchronousBinary.Tsirelson.Physical
open Matrix
open scoped ComplexOrder

abbrev Mat (ι : Type*) := Matrix ι ι ℂ
abbrev Quad (ι : Type*) := Fin 4 → Mat ι
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exactly the physical data of Lemma 7.1 used for the differential. -/
structure Block (ι : Type*) [Fintype ι] [DecidableEq ι] where
  s : Quad ι
  w : Fin 4 → ℝ
  b : ℝ
  weights : ∀ i, 0 < w i
  self : ∀ i, IsSelfAdjoint (s i)
  sq : ∀ i, s i * s i = 1
  tr : ∀ i, (s i).trace ^ 2 = 1
  balance : ∑ i, w i • s i = b • (1 : Mat ι)
  irreducible : ∀ X : Mat ι, (∀ i, Commute X (s i)) → ∃ c : ℂ, X = c • 1

def D (s : Mat ι) : Mat ι →ₗ[ℂ] Mat ι where
  toFun X := X*s-s*X
  map_add' X Y := by simp only [add_mul,mul_add]; abel
  map_smul' z X := by simp only [smul_mul_assoc,mul_smul_comm,smul_sub,RingHom.id_apply]

lemma D_apply (s X : Mat ι) : D s X = X*s-s*X := rfl

lemma D_pair (s X Y : Mat ι) :
    (D s X * Y).trace = -(X * D s Y).trace := by
  rw [D_apply,D_apply,sub_mul,mul_sub,trace_sub,trace_sub,
    mul_assoc X s Y,mul_assoc s X Y,trace_mul_comm s,← mul_assoc X Y s,neg_sub]

lemma D_star {s : Mat ι} (hs : IsSelfAdjoint s) (X : Mat ι) :
    D s (star X) = -star (D s X) := by
  rw [D_apply,D_apply,star_sub,star_mul,star_mul,hs.star_eq,neg_sub]

lemma D_anticomm {s : Mat ι} (hs : s*s = 1) (X : Mat ι) :
    D s X * s + s * D s X = 0 := by
  rw [D_apply,sub_mul,mul_sub,mul_assoc X s s,← mul_assoc s s X,hs,mul_one,one_mul,
    mul_assoc]
  abel

lemma D_sq {s : Mat ι} (hs : s*s = 1) (X : Mat ι) :
    D s (D s X) = (2:ℂ) • (X - s*X*s) := by
  rw [D_apply,D_apply,sub_mul,mul_sub,mul_assoc X s s,← mul_assoc s s X,hs,mul_one,one_mul,
    ← mul_assoc s X s]
  module

def E : Mat ι →ₗ[ℂ] Mat ι where
  toFun X := (X.trace / (Fintype.card ι : ℂ)) • (1 : Mat ι)
  map_add' X Y := by rw [trace_add,add_div,add_smul]
  map_smul' z X := by rw [trace_smul,smul_eq_mul,mul_div_assoc,smul_smul,RingHom.id_apply]

lemma E_apply (X : Mat ι) : E X = (X.trace / (Fintype.card ι : ℂ)) • (1 : Mat ι) := rfl

lemma E_pair (X Y : Mat ι) : (E X * Y).trace = (X * E Y).trace := by
  rw [E_apply,E_apply,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,trace_smul,
    trace_smul,smul_eq_mul,smul_eq_mul]
  ring

lemma E_star (X : Mat ι) : E (star X) = star (E X) := by
  rw [E_apply,E_apply,Matrix.star_eq_conjTranspose,trace_conjTranspose,star_smul,star_one,
    star_div₀,star_natCast]

@[simp] lemma E_D (s X : Mat ι) : E (D s X) = 0 := by
  rw [E_apply,D_apply,trace_sub,trace_mul_comm,sub_self,zero_div,zero_smul]

@[simp] lemma D_E (s X : Mat ι) : D s (E X) = 0 := by
  rw [D_apply,E_apply,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,sub_self]

variable [Nonempty ι]

@[simp] lemma E_one : E (1 : Mat ι) = 1 := by
  rw [E_apply,trace_one,div_self (by positivity),one_smul]

@[simp] lemma E_E (X : Mat ι) : E (E X) = E X := by
  rw [E_apply X,map_smul,E_one]

namespace Block
variable (p : Block ι)

def lap : Mat ι →ₗ[ℂ] Mat ι := E + ∑ i, (D (p.s i)).comp (D (p.s i))

omit [Nonempty ι] in
lemma lap_apply (X : Mat ι) : p.lap X = E X + ∑ i, D (p.s i) (D (p.s i) X) := by
  simp only [lap,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.comp_apply]

@[simp] lemma E_lap (X : Mat ι) : E (p.lap X) = E X := by
  simp [lap_apply]

@[simp] lemma lap_E (X : Mat ι) : p.lap (E X) = E X := by
  simp [lap_apply]

omit [Nonempty ι] in
lemma lap_pair (X Y : Mat ι) : (p.lap X * Y).trace = (X * p.lap Y).trace := by
  rw [lap_apply,lap_apply,add_mul,mul_add,trace_add,trace_add,E_pair,
    Finset.sum_mul,Finset.mul_sum,trace_sum,trace_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [D_pair,D_pair,neg_neg]

omit [Nonempty ι] in
lemma lap_star (X : Mat ι) : p.lap (star X) = star (p.lap X) := by
  simp only [lap_apply,E_star,star_add,star_sum,D_star (p.self _),map_neg,neg_neg]

/-- Positivity of the double commutators identifies the kernel before
inversion without choosing bases of eigenspaces. -/
theorem lap_injective : Function.Injective p.lap := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro X hX
  have hE : E X = 0 := by rw [← p.E_lap,hX,map_zero]
  have hz : ∑ i, D (p.s i) (D (p.s i) X) = 0 := by
    rwa [lap_apply,hE,zero_add] at hX
  have hgram (i : Fin 4) : (star X * D (p.s i) (D (p.s i) X)).trace =
      (star (D (p.s i) X) * D (p.s i) X).trace := by
    rw [← neg_neg ((star X * _).trace),← D_pair,D_star (p.self _),neg_mul,trace_neg,neg_neg]
  have hsum : ∑ i, (star (D (p.s i) X) * D (p.s i) X).trace = 0 := by
    simp_rw [← hgram]
    rw [← trace_sum,← Finset.mul_sum,hz,mul_zero,trace_zero]
  have hcomm (i : Fin 4) : Commute X (p.s i) := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => (posSemidef_conjTranspose_mul_self (D (p.s j) X)).trace_nonneg)).mp
        hsum i (Finset.mem_univ i)
    exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp h)
  obtain ⟨c,hc⟩ := p.irreducible X hcomm
  rwa [hc,map_smul,E_one,← hc] at hE

def R : Mat ι →ₗ[ℂ] Mat ι := (LinearEquiv.ofBijective p.lap
  ⟨p.lap_injective,LinearMap.injective_iff_surjective.mp p.lap_injective⟩).symm.toLinearMap

@[simp] lemma lap_R (X : Mat ι) : p.lap (p.R X) = X :=
  (LinearEquiv.ofBijective p.lap
    ⟨p.lap_injective,LinearMap.injective_iff_surjective.mp p.lap_injective⟩).apply_symm_apply X

@[simp] lemma R_lap (X : Mat ι) : p.R (p.lap X) = X :=
  p.lap_injective (p.lap_R _)

@[simp] lemma E_R (X : Mat ι) : E (p.R X) = E X := by rw [← p.E_lap,p.lap_R]
@[simp] lemma R_E (X : Mat ι) : p.R (E X) = E X := by
  apply p.lap_injective
  rw [p.lap_R,p.lap_E]

lemma R_pair (X Y : Mat ι) : (p.R X * Y).trace = (X * p.R Y).trace := by
  simpa only [p.lap_R] using (p.lap_pair (p.R X) (p.R Y)).symm

lemma R_star (X : Mat ι) : p.R (star X) = star (p.R X) := by
  apply p.lap_injective
  rw [lap_R,lap_star,lap_R]

/-- The generator includes the imaginary unit from the paper, so the
output on self-adjoint inputs is skew. -/
def T (i : Fin 4) : Mat ι →ₗ[ℂ] Mat ι :=
  (p.w i)⁻¹ • (D (p.s i)).comp p.R

def U (i : Fin 4) : Mat ι →ₗ[ℂ] Mat ι :=
  -(p.w i)⁻¹ • p.R.comp (D (p.s i))

lemma T_apply (i : Fin 4) (X : Mat ι) : p.T i X = (p.w i)⁻¹ • D (p.s i) (p.R X) := rfl
lemma U_apply (i : Fin 4) (X : Mat ι) : p.U i X = -(p.w i)⁻¹ • p.R (D (p.s i) X) := rfl

lemma adj (i : Fin 4) (X Y : Mat ι) : (p.T i X * Y).trace = (X * p.U i Y).trace := by
  rw [T_apply,U_apply,smul_mul_assoc,mul_smul_comm,trace_smul,trace_smul,D_pair,R_pair,
    neg_smul,smul_neg]

@[simp] lemma E_U (i : Fin 4) (X : Mat ι) : E (p.U i X) = 0 := by
  simp [U_apply,LinearMap.map_smul_of_tower]

lemma star_T (i : Fin 4) (X : Mat ι) : p.T i (star X) = -star (p.T i X) := by
  rw [T_apply,T_apply,R_star,D_star (p.self _),star_smul,star_trivial ((p.w i)⁻¹),smul_neg]

lemma star_U (i : Fin 4) (X : Mat ι) : p.U i (star X) = -star (p.U i X) := by
  rw [U_apply,U_apply,D_star (p.self _),map_neg,R_star,star_smul,star_trivial (-(p.w i)⁻¹),smul_neg]

theorem lift (X : Mat ι) : ∑ i, p.w i • D (p.s i) (p.T i X) = X - E X := by
  have he (i : Fin 4) : p.w i • D (p.s i) (p.T i X) = D (p.s i) (D (p.s i) (p.R X)) := by
    rw [T_apply,LinearMap.map_smul_of_tower,smul_inv_smul₀ (p.weights i).ne']
  simp_rw [he]
  have h := p.lap_R X
  rw [lap_apply,E_R,add_comm] at h
  exact eq_sub_of_add_eq h

theorem dual (X : Mat ι) : ∑ i, p.w i • p.U i (D (p.s i) X) = E X - X := by
  have he (i : Fin 4) : p.w i • p.U i (D (p.s i) X) = -p.R (D (p.s i) (D (p.s i) X)) := by
    rw [U_apply,neg_smul,smul_neg,smul_inv_smul₀ (p.weights i).ne']
  simp_rw [he]
  rw [Finset.sum_neg_distrib,← map_sum]
  have h := p.R_lap X
  rw [lap_apply,map_add,R_E] at h
  conv_rhs => rhs; rw [← h]
  abel

end Block
end SynchronousBinary.Tsirelson.Physical
