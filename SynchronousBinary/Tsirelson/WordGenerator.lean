import SynchronousBinary.Tsirelson.WordGeneratorEdge

/-! Explicit generators in §9.2. The first and second pairs share the
diagonal input by alternating prefix sums, while the entire off-diagonal
input is realized by a common rotation of the second pair. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Generator
open Matrix Response
open Rigid (Site)
open Physical (realW realS)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
variable {n : ℕ} (w : Rigid.Weights n)

def centered (n : ℕ) : Rigid.Mat n →ₗ[ℝ] Rigid.Mat n where
  toFun X := X - (X.trace / (Fintype.card (Site n):ℝ)) • (1 : Rigid.Mat n)
  map_add' X Y := by
    rw [trace_add,add_div,add_smul]
    abel
  map_smul' c X := by
    rw [trace_smul,smul_eq_mul,mul_div_assoc,smul_sub,smul_smul,RingHom.id_apply]

theorem centered_apply (X : Rigid.Mat n) :
    centered n X = X - (X.trace / (Fintype.card (Site n):ℝ)) • (1:Rigid.Mat n) := rfl

theorem centered_of_trace {X : Rigid.Mat n} (h : X.trace = 0) : centered n X = X := by
  rw [centered_apply,h,zero_div,zero_smul,sub_zero]

theorem trace_centered (X : Rigid.Mat n) : (centered n X).trace = 0 := by
  rw [centered_apply,trace_sub,trace_smul,smul_eq_mul,trace_one,div_mul_cancel₀,sub_self]
  positivity

theorem centered_transpose (X : Rigid.Mat n) :
    centered n Xᵀ = (centered n X)ᵀ := by
  rw [centered_apply,centered_apply,trace_transpose,transpose_sub,transpose_smul,transpose_one]

def leftVel (n : ℕ) : Rigid.Mat n →ₗ[ℝ] (Site n → ℝ) where
  toFun X i := Band.chainP X i i
  map_add' X Y := by
    funext i
    simp only [Band.chainP,diagonal_apply_eq,Matrix.add_apply,Pi.add_apply,Finset.sum_add_distrib]
    split <;> ring
  map_smul' c X := by
    funext i
    simp only [Band.chainP,diagonal_apply_eq,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,← Finset.mul_sum]
    split <;> ring

def rightVel (n : ℕ) : Rigid.Mat n →ₗ[ℝ] (Site n → ℝ) where
  toFun X i := X i i - leftVel n X i
  map_add' X Y := by
    funext i
    rw [map_add,Matrix.add_apply,Pi.add_apply,Pi.add_apply]
    ring
  map_smul' c X := by
    funext i
    rw [map_smul,Matrix.smul_apply,Pi.smul_apply,Pi.smul_apply,RingHom.id_apply,smul_sub]

theorem leftVel_diag (X : Rigid.Mat n) :
    diagonal (leftVel n X) = Band.chainP X := by
  change diagonal (Band.chainP X).diag = _
  simp [Band.chainP]

theorem leftVel_flip (X : Rigid.Mat n) (i : Site n) :
    leftVel n X (w.first.flip i) = -leftVel n X i := Band.Contrast.chainP_flip X i

theorem rightVel_flip (X : Rigid.Mat n) (ht : X.trace = 0) (i : Site n) :
    rightVel n X (w.second.flip i) = -rightVel n X i := by
  simpa only [Band.chainQ,Matrix.sub_apply,diagonal_apply_eq,diag_apply] using!
    Band.Contrast.chainQ_flip X ht i

theorem leftVel_transpose (X : Rigid.Mat n) : leftVel n Xᵀ = leftVel n X := by
  funext i
  simp [leftVel,Band.chainP]

theorem rightVel_transpose (X : Rigid.Mat n) : rightVel n Xᵀ = rightVel n X := by
  funext i
  simp [rightVel,leftVel_transpose]

def J : Rigid.Mat n →ₗ[ℝ] Rigid.Mat n where
  toFun X := Matrix.of fun i j => X i j / (w.x i - w.x j)
  map_add' X Y := by ext i j; simp [add_div]
  map_smul' c X := by ext i j; simp [mul_div_assoc]

theorem J_transpose (X : Rigid.Mat n) : J w Xᵀ = -(J w X)ᵀ := by
  ext i j
  simp only [J,LinearMap.coe_mk,AddHom.coe_mk,of_apply,transpose_apply,Matrix.neg_apply]
  rw [← neg_sub (w.x i),div_neg,neg_neg]

theorem J_lift (X : Rigid.Mat n) :
    bracket (J w X) w.second.D = X - diagonal X.diag := by
  ext i j
  simp only [bracket,J,LinearMap.coe_mk,AddHom.coe_mk,of_apply,Rigid.Pair.D,
    Matrix.sub_apply,mul_diagonal,diagonal_mul,diagonal_apply,diag_apply]
  change X i j / (w.x i - w.x j) * (w.b - w.x j) -
    (w.b - w.x i) * (X i j / (w.x i - w.x j)) = _
  by_cases h : i = j
  · simp [h]
  rw [if_neg h]
  have hx := sub_ne_zero.mpr (w.x_injective.ne h)
  field_simp
  ring

theorem J_single (a b : Site n) :
    J w (single a b 1) = (w.x a - w.x b)⁻¹ • single a b 1 := by
  ext i j
  simp only [J,LinearMap.coe_mk,AddHom.coe_mk,of_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := h
    simp
  · simp

def leftInput (n : ℕ) := (leftVel n).comp (centered n)
def rightInput (n : ℕ) := (rightVel n).comp (centered n)

def T : Fin 4 → Rigid.Mat n →ₗ[ℝ] Rigid.Mat n :=
  ![(Edge.A w.first + Edge.B w.first).comp (leftInput n),
    (Edge.B w.first).comp (leftInput n),
    (Edge.A w.second + Edge.B w.second).comp (rightInput n) + J w,
    (Edge.B w.second).comp (rightInput n) + J w]

theorem T₀ (X : Rigid.Mat n) :
    T w 0 X = Edge.A w.first (leftVel n (centered n X)) +
      Edge.B w.first (leftVel n (centered n X)) := rfl

theorem T₁ (X : Rigid.Mat n) :
    T w 1 X = Edge.B w.first (leftVel n (centered n X)) := rfl

theorem T₂ (X : Rigid.Mat n) :
    T w 2 X = Edge.A w.second (rightVel n (centered n X)) +
      Edge.B w.second (rightVel n (centered n X)) + J w X := rfl

theorem T₃ (X : Rigid.Mat n) :
    T w 3 X = Edge.B w.second (rightVel n (centered n X)) + J w X := rfl

theorem T_transpose (i : Fin 4) (X : Rigid.Mat n) : T w i Xᵀ = -(T w i X)ᵀ := by
  have hl := leftVel_flip w (centered n X)
  have hr := rightVel_flip w (centered n X) (trace_centered X)
  fin_cases i
  · change T w 0 Xᵀ = -(T w 0 X)ᵀ
    rw [T₀,T₀,centered_transpose,leftVel_transpose,Edge.skew_sum w.first hl,neg_neg]
  · change T w 1 Xᵀ = -(T w 1 X)ᵀ
    rw [T₁,T₁,centered_transpose,leftVel_transpose,Edge.skew_B w.first hl,neg_neg]
  · change T w 2 Xᵀ = -(T w 2 X)ᵀ
    rw [T₂,T₂,centered_transpose,rightVel_transpose,transpose_add,
      Edge.skew_sum w.second hr,J_transpose]
    abel
  · change T w 3 Xᵀ = -(T w 3 X)ᵀ
    rw [T₃,T₃,centered_transpose,rightVel_transpose,transpose_add,
      Edge.skew_B w.second hr,J_transpose]
    abel

theorem bracket_common (X Y Z U V : Rigid.Mat n) (a b : ℝ) :
    a • bracket (X+Z) U + b • bracket (Y+Z) V =
    a • bracket X U + b • bracket Y V + bracket Z (a • U + b • V) := by
  simp only [bracket,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  module

theorem left_sum (X : Rigid.Mat n) :
    realW w 0 • bracket (T w 0 X) (realS w 0) +
      realW w 1 • bracket (T w 1 X) (realS w 1) =
      Band.chainP (centered n X) := by
  rw [T₀,T₁,← leftVel_diag]
  exact Edge.lift w.first (leftVel_flip w _)

theorem left_diagonal (X : Rigid.Mat n) (hX : X.trace = 0) :
    realW w 0 • bracket (T w 0 X) (realS w 0) +
      realW w 1 • bracket (T w 1 X) (realS w 1) =
      Band.chainP X := by rw [left_sum,centered_of_trace hX]

theorem right_sum (X : Rigid.Mat n) :
    realW w 2 • bracket (T w 2 X) (realS w 2) +
      realW w 3 • bracket (T w 3 X) (realS w 3) =
      diagonal (rightVel n (centered n X)) + (X - diagonal X.diag) := by
  rw [T₂,T₃,← Edge.lift w.second (rightVel_flip w (centered n X) (trace_centered X)),
    ← J_lift w X, ← w.second.sum_eq]
  exact bracket_common _ _ _ _ _ _ _

theorem T_lift (X : Rigid.Mat n) :
    ∑ i, realW w i • bracket (T w i X) (realS w i) =
    X - (X.trace / (Fintype.card (Site n) : ℝ)) • (1 : Rigid.Mat n) := by
  rw [Fin.sum_univ_four,add_assoc (_+_),left_sum,right_sum,← leftVel_diag,
    ← centered_apply]
  have h (Y : Rigid.Mat n) :
      diagonal (leftVel n Y) + diagonal (rightVel n Y) = diagonal Y.diag := by
    rw [diagonal_add]
    congr 1
    funext i
    change leftVel n Y i + (Y i i - leftVel n Y i) = _
    rw [add_sub_cancel]
    rfl
  rw [← add_assoc,h]
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · simp [centered_apply,hij]

theorem T_zero_diag (i : Fin 4) (X : Rigid.Mat n) (h : ∀ j, X j j = 0) :
    T w i X = if i.val < 2 then 0 else J w X := by
  have ht : X.trace = 0 := by simp [trace,h]
  have hp : leftVel n X = 0 := by
    ext j
    simp [leftVel,Band.chainP,h]
  have hq : rightVel n X = 0 := by
    ext j
    simp [rightVel,h,hp]
  fin_cases i
  · change T w 0 X = 0
    simp [T₀,centered_of_trace ht,hp]
  · change T w 1 X = 0
    simp [T₁,centered_of_trace ht,hp]
  · change T w 2 X = J w X
    simp [T₂,centered_of_trace ht,hq]
  · change T w 3 X = J w X
    simp [T₃,centered_of_trace ht,hq]

theorem T_single (i : Fin 4) {a b : Site n} (hab : a ≠ b) :
    T w i (single a b 1) = if i.val < 2 then 0 else (w.x a-w.x b)⁻¹ • single a b 1 := by
  rw [T_zero_diag,J_single]
  intro j
  rw [Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := h
    exact (hab rfl).elim
  · rfl

theorem T_one (i : Fin 4) : T w i 1 = 0 := by
  have he : centered n 1 = 0 := by
    rw [centered_apply,trace_one,div_self (by positivity),one_smul,sub_self]
  have hj : J w 1 = 0 := by
    ext a b
    by_cases h : a = b <;> simp [J,h]
  fin_cases i
  · change T w 0 1 = 0
    simp [T₀,he]
  · change T w 1 1 = 0
    simp [T₁,he]
  · change T w 2 1 = 0
    simp [T₂,he,hj]
  · change T w 3 1 = 0
    simp [T₃,he,hj]

end SynchronousBinary.Tsirelson.Word.Generator
