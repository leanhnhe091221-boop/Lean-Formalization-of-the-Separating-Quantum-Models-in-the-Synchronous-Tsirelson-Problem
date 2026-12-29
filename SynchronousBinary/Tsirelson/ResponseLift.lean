import SynchronousBinary.Tsirelson.ResponseFace
import SynchronousBinary.Tsirelson.BandHessian

/-! §12.3. Real physical tensors, auxiliary trace pairings and the
centering operation for the corner projections. The physical trace
has the ordinary normalization of Section 12. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace SynchronousBinary.Tsirelson.Response.Lift

abbrev Mat (A : Type*) (d : ℕ) := Matrix (Fin d) (Fin d) A

variable {d : ℕ} {A : Type*}

section Algebra
variable [Ring A] [Algebra ℝ A]

def tensor (M : Band.Mat d) (b : A) : Mat A d := Matrix.of fun i j => M i j • b

@[simp] lemma tensor_apply (M : Band.Mat d) (b : A) (i j) :
    tensor M b i j = M i j • b := rfl

def read (M : Band.Mat d) (X : Mat A d) : A := ∑ i, ∑ j, M i j • X j i

lemma read_eq (M : Band.Mat d) (X : Mat A d) :
    read M X = (tensor M (1:A) * X).trace := by
  simp [read,Matrix.trace,Matrix.mul_apply]

lemma read_tensor (M N : Band.Mat d) (a : A) :
    read M (tensor N a) = (M*N).trace • a := by
  simp [read,Matrix.trace,Matrix.mul_apply,Finset.sum_smul,smul_smul]

lemma tensor_trace (M : Band.Mat d) (b : A) : (tensor M b).trace = M.trace • b := by
  simp [Matrix.trace,Finset.sum_smul]

lemma tensor_mul (M N : Band.Mat d) (a b : A) :
    tensor M a * tensor N b = tensor (M*N) (a*b) := by
  ext i j
  simp only [Matrix.mul_apply,Finset.sum_smul,tensor_apply,smul_mul_smul_comm]

lemma tensor_star [StarRing A] [StarModule ℝ A] (M : Band.Mat d) (a : A) :
    star (tensor M a) = tensor M.transpose (star a) := by
  ext i j
  simp [star_smul]

lemma tensor_mixed (M : Band.Mat d) (a : A) (X : Mat A d) :
    (tensor M a * X).trace = a * read M X := by
  simp [read,Matrix.trace,Matrix.mul_apply,Finset.mul_sum]

def center (Q : Fin d → A) (i : Fin d) := Q i - (1/2 : ℝ) • (1 : A)

lemma center_star [StarRing A] [StarModule ℝ A] {Q : Fin d → A}
    (h : ∀ i, IsStarProjection (Q i)) (i : Fin d) :
    IsSelfAdjoint (center Q i) := by
  unfold IsSelfAdjoint center
  rw [star_sub,(h i).isSelfAdjoint.star_eq,star_smul,star_trivial (1/2:ℝ),star_one]

lemma center_sq {Q : Fin d → A} (h : ∀ i, Q i * Q i = Q i) (i : Fin d) :
    center Q i * center Q i = (1/4 : ℝ) • (1 : A) := by
  rw [center,sub_mul,mul_sub,mul_sub,h,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    mul_one,one_mul,one_mul]
  module

end Algebra

section State
open scoped ComplexOrder
variable [CStarAlgebra A] [PartialOrder A] (θ : A →ₚ[ℂ] ℂ)

def trace (X : Mat A d) := (θ X.trace).re

def moment (Q : Fin d → A) : Data d := fun i j => (θ (Q i * Q j)).re

def pair (B Y : Fin d → A) := ∑ i, (θ (B i * Y i)).re

def bias (ρ : Fin d → ℝ) (B : Fin d → A) :=
  ∑ i, (|ρ i| / 2 - ρ i * (θ (B i)).re)

def offset (ρ : Fin d → ℝ) := ∑ i, (|ρ i| / 2 + ρ i / 2)

lemma trace_tensor_sum (M : Fin d → Band.Mat d) (B : Fin d → A) (X : Mat A d) :
    trace θ ((∑ i, tensor (M i) (B i)) * X) =
      pair θ B (fun i => read (M i) X) := by
  simp only [trace,Finset.sum_mul,Matrix.trace_sum,tensor_mixed,map_sum,Complex.re_sum,pair]

lemma trace_two_sums (M N : Fin d → Band.Mat d) (B : Fin d → A) :
    trace θ ((∑ i, tensor (M i) (B i)) * ∑ j, tensor (N j) (B j)) =
      quad (fun i j => (M i * N j).trace) (moment θ B) := by
  simp only [trace,Finset.sum_mul_sum,tensor_mul,Matrix.trace_sum,tensor_trace,
    map_sum,Complex.re_sum,quad,moment,← Complex.coe_smul,map_smul,smul_eq_mul,
    Complex.re_ofReal_mul]

lemma center_moment (hθ : θ 1 = 1) (Q : Fin d → A) (i j : Fin d) :
    moment θ (center Q) i j =
      moment θ Q i j - (θ (Q i)).re / 2 - (θ (Q j)).re / 2 + 1/4 := by
  simp only [moment,center,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,map_sub,← Complex.coe_smul,map_smul,smul_eq_mul,Complex.re_ofReal_mul,
    Complex.sub_re,hθ,Complex.ofReal_re]
  ring

lemma center_quad (hθ : θ 1 = 1) (Q : Fin d → A) (M : Data d)
    (hr : ∀ i, ∑ j, M i j = 0) (hc : ∀ j, ∑ i, M i j = 0) :
    quad M (moment θ (center Q)) = quad M (moment θ Q) := by
  have h : ∑ i, ∑ j, M i j * ((θ (Q j)).re / 2) = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul,hc]
  simp only [quad,center_moment θ hθ,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,h]
  simp [← Finset.sum_mul,hr]

lemma center_bias (hθ : θ 1 = 1) (Q : Fin d → A) (hq : ∀ i, IsStarProjection (Q i))
    (ρ : Fin d → ℝ) :
    bias θ ρ (center Q) = lin (-ρ) (moment θ Q) + offset ρ := by
  rw [bias,lin,offset,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [moment,center,Pi.neg_apply,(hq i).isIdempotentElem.eq,map_sub,
    ← Complex.coe_smul,map_smul,smul_eq_mul,Complex.re_ofReal_mul,Complex.sub_re,hθ,Complex.one_re]
  ring

end State
end SynchronousBinary.Tsirelson.Response.Lift
