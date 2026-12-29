import SynchronousBinary.Tsirelson.HornGridMesh

/-! Rounding the scalar tails of a partition on a uniform dual grid.
Grouping whole cells preserves orthogonality exactly. The operator error
is one mesh step, independently of the dimension of the algebra. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.Weighted.Horn.Twice
open MatrixAnalysis Rigid.LinearRepair
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator CStarAlgebra
variable {A : Type} [CStarAlgebra A] {n m D d : ℕ}

lemma diag_mul_P (E : Partition A n) (w : Fin n → ℝ) (j : Fin n) :
    E.diag w * E.P j = w j • E.P j := by
  rw [Partition.diag, Finset.sum_mul, Finset.sum_eq_single j]
  · rw [smul_mul_assoc,(E.proj j).isIdempotentElem.eq]
  · intro i _ hij
    rw [smul_mul_assoc,E.orth i j hij,smul_zero]
  · simp

lemma diag_mul (E : Partition A n) (w z : Fin n → ℝ) :
    E.diag w * E.diag z = E.diag (fun j => w j * z j) := by
  change E.diag w * (∑ j, z j • E.P j) = ∑ j, (w j * z j) • E.P j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mul_smul_comm,diag_mul_P,smul_smul,mul_comm (z j)]

lemma diag_const (E : Partition A n) (c : ℝ) :
    E.diag (fun _ => c) = c • (1:A) := by
  rw [Partition.diag,←Finset.smul_sum,E.total]

lemma diag_pow (E : Partition A n) (w : Fin n → ℝ) (k : ℕ) :
    (E.diag w)^k = E.diag (fun j => (w j)^k) := by
  induction k with
  | zero => simp [diag_const]
  | succ k ih =>
    rw [pow_succ,ih,diag_mul]
    simp only [pow_succ]

def group (E : Partition A n) (f : Fin n → Fin m) : Partition A m where
  P j := E.diag fun i => if f i = j then 1 else 0
  proj j := by
    refine ⟨?_,E.diag_isSelfAdjoint _⟩
    rw [IsIdempotentElem,diag_mul]
    apply congrArg (E.diag)
    funext i
    split <;> simp
  orth j k hj := by
    rw [diag_mul,Partition.diag]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : f i = j
    · simp [hi,hj]
    · simp [hi]
  total := by
    rw [←E.total] -- sum one copy per original cell
    simp only [Partition.diag]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ite_smul]

lemma group_diag (E : Partition A n) (f : Fin n → Fin m) (w : Fin m → ℝ) :
    (group E f).diag w = E.diag (fun i => w (f i)) := by
  simp only [group,Partition.diag,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ite_smul]

variable [PartialOrder A]

lemma diag_trace (E : Partition A n) (τ : A →ₚ[ℂ] ℂ) (w : Fin n → ℝ) :
    (τ (E.diag w)).re = ∑ i, w i * (τ (E.P i)).re := by
  simp only [Partition.diag,map_sum,Complex.re_sum,←Complex.coe_smul,map_smul,
    smul_eq_mul,Complex.re_ofReal_mul]

lemma tail_diag (E : Partition A (D+1)) (τ : A →ₚ[ℂ] ℂ) (p : Fin D) :
    E.tail τ p = (τ (E.diag (fun i => if p.val < i.val then 1 else 0))).re := by
  rw [diag_trace,Partition.tail]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

lemma group_tail (B : Partition (CMatrix d) D) (hB : Uniform B)
    (f : Fin D → Fin (D+1)) (r : Fin D) :
    (group B f).tail (matrixTrace d) r =
      ∑ p, if r.val < (f p).val then 1 / (D:ℝ) else 0 := by
  rw [tail_diag,group_diag,diag_trace]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [matrixTrace_eq,hB p]
  split <;> simp

lemma uniform_power {e : ℕ} (Y : Partition (CMatrix e) D) (hY : Uniform Y)
    (w : Fin D → ℝ) (k : ℕ) :
    (normalizedTrace ((Y.diag w)^k)).re = ∑ r, (w r)^k * (1 / (D:ℝ)) := by
  rw [← matrixTrace_eq,diag_pow,diag_trace]
  simp only [matrixTrace_eq,hY _]

lemma mass_total (E : Partition A n) (τ : A →ₚ[ℂ] ℂ) (h1 : τ 1 = 1) :
    ∑ i, (τ (E.P i)).re = 1 := by
  rw [←Complex.re_sum,←map_sum,E.total,h1,Complex.one_re]

def rounded (x : Fin D → ℝ) (hx : ∀ p, x p ∈ Set.Icc (0:ℝ) 1) (p : Fin D) :
    Fin (D+1) :=
  ⟨⌊(D:ℝ) * x p⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (hx p).2))⟩

lemma rounded_gap (hD : 0 < D) (x : Fin D → ℝ) (hx : ∀ p, x p ∈ Set.Icc (0:ℝ) 1)
    (p : Fin D) :
    x p - ((rounded x hx p).val:ℝ) / D ∈ Set.Icc (0:ℝ) (1 / D) := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  change x p - (⌊(D:ℝ)*x p⌋₊:ℝ) / D ∈ _
  constructor
  · rw [sub_nonneg,div_le_iff₀ hd,mul_comm (x p)]
    exact Nat.floor_le (mul_nonneg hd.le (hx p).1)
  · rw [sub_le_iff_le_add,←add_div,le_div_iff₀ hd,mul_comm (x p),add_comm]
    exact (Nat.lt_floor_add_one _).le

variable [StarOrderedRing A]

theorem round_grid (hD : 0 < D) (B : Partition A D) (x : Fin D → ℝ)
    (hx : ∀ p, x p ∈ Set.Icc (0:ℝ) 1) :
    ‖(group B (rounded x hx)).grid - B.diag x‖ ≤ (1:ℝ)/D := by
  let y (p : Fin D) := x p - ((rounded x hx p).val:ℝ) / D
  have he : B.diag x - (group B (rounded x hx)).grid = B.diag y := by
    rw [Partition.grid,group_diag]
    simp only [Partition.diag,y,sub_smul,Finset.sum_sub_distrib]
  have hy : 0 ≤ B.diag y :=
    Finset.sum_nonneg fun i _ => smul_nonneg (rounded_gap hD x hx i).1 (B.proj i).nonneg
  rw [norm_sub_rev,he]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity : (0:ℝ) ≤ 1/D) hy).mpr
  rw [Algebra.algebraMap_eq_smul_one,←diag_const B]
  exact Finset.sum_le_sum fun i _ =>
    smul_le_smul_of_nonneg_right (rounded_gap hD x hx i).2 (B.proj i).nonneg

end SynchronousBinary.Tsirelson.Weighted.Horn.Twice
