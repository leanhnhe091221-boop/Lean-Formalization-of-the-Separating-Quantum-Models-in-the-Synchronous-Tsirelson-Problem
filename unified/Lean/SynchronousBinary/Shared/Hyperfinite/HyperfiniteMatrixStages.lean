import SynchronousBinary.Matrix.Analysis.MatrixUltratrace
import SynchronousBinary.Matrix.Analysis.MatrixDirectSum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Order.Nat

/-! Factorial full-matrix stages with compatible isometric trace-preserving identity amplifications. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.HyperfiniteConstruction
open Matrix MatrixAnalysis Filter
open scoped Topology ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def identityAmplification : Matrix I I ℂ →⋆ₐ[ℂ] Matrix (I × J) (I × J) ℂ where
  toFun a := a ⊗ₖ (1 : Matrix J J ℂ)
  map_one' := Matrix.one_kronecker_one
  map_zero' := Matrix.zero_kronecker _
  map_add' := fun a b => Matrix.add_kronecker a b _
  map_mul' := by intro a b; simp [← Matrix.mul_kronecker_mul]
  commutes' := by
    intro z
    simp only [Algebra.algebraMap_eq_smul_one,Matrix.smul_kronecker,Matrix.one_kronecker_one]
  map_star' := by
    intro a
    simp [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker]

theorem identityAmplification_injective [Nonempty J] :
    Function.Injective (identityAmplification (I := I) (J := J)) := by
  intro a b hab
  obtain ⟨j⟩ := ‹Nonempty J›
  ext x y
  have h := congrFun (congrFun hab (x,j)) (y,j)
  simpa [identityAmplification,Matrix.kronecker_apply] using h

theorem identityAmplification_norm (a : Matrix I I ℂ) [Nonempty J] :
    ‖identityAmplification (J := J) a‖=‖a‖ :=
  NonUnitalStarAlgHom.norm_map _ identityAmplification_injective a

theorem identityAmplification_trace (a : Matrix I I ℂ) :
    Matrix.trace (identityAmplification (J := J) a)=Matrix.trace a*Fintype.card J := by
  simp [identityAmplification,Matrix.trace_kronecker]

def Stage : ℕ → Type
  | 0 => Unit
  | n+1 => Stage n × Fin (n+2)

instance stageFintype : (n : ℕ) → Fintype (Stage n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => by
    letI := stageFintype n
    exact inferInstanceAs (Fintype (Stage n × Fin (n+2)))

instance stageNonempty : (n : ℕ) → Nonempty (Stage n)
  | 0 => inferInstanceAs (Nonempty Unit)
  | n+1 => by
    letI := stageNonempty n
    exact inferInstanceAs (Nonempty (Stage n × Fin (n+2)))

instance stageDecidableEq : (n : ℕ) → DecidableEq (Stage n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => by
    letI := stageDecidableEq n
    exact inferInstanceAs (DecidableEq (Stage n × Fin (n+2)))

abbrev StageMatrix (n : ℕ) := Matrix (Stage n) (Stage n) ℂ

def step (n : ℕ) : StageMatrix n →⋆ₐ[ℂ] StageMatrix (n+1) := identityAmplification

theorem step_injective (n : ℕ) : Function.Injective (step n) :=
  identityAmplification_injective

theorem stage_card (n : ℕ) : Fintype.card (Stage n)=(n+1).factorial := by
  induction n with
  | zero => simp [Stage,stageFintype]
  | succ n ih =>
    change Fintype.card (Stage n × Fin (n+2)) = (n+1+1).factorial
    rw [Fintype.card_prod,Fintype.card_fin,ih,Nat.factorial_succ (n+1)]
    ring

def embed {n m : ℕ} (h : n ≤ m) : StageMatrix n →⋆ₐ[ℂ] StageMatrix m :=
  Nat.leRecOn h (fun {k} f => (step k).comp f) (StarAlgHom.id ℂ (StageMatrix n))

@[simp] theorem embed_refl (n : ℕ) : embed (le_refl n)=StarAlgHom.id ℂ (StageMatrix n) :=
  Nat.leRecOn_self _

theorem embed_succ {n m : ℕ} (h : n ≤ m) :
    embed (h.trans (Nat.le_succ m))=(step m).comp (embed h) :=
  Nat.leRecOn_succ h _

theorem embed_trans {n m k : ℕ} (h : n ≤ m) (g : m ≤ k) :
    embed (h.trans g)=(embed g).comp (embed h) := by
  induction g with
  | refl => simp
  | @step k g ih =>
    rw [embed_succ (h.trans g),embed_succ g,ih]
    rfl

theorem embed_injective {n m : ℕ} (h : n ≤ m) : Function.Injective (embed h) := by
  induction h with
  | refl =>
    rw [embed_refl]
    exact fun a b hab => hab
  | @step m h ih =>
    rw [embed_succ h]
    exact (step_injective m).comp ih

theorem embed_norm {n m : ℕ} (h : n ≤ m) (a : StageMatrix n) : ‖embed h a‖=‖a‖ :=
  NonUnitalStarAlgHom.norm_map _ (embed_injective h) a

def stageTrace {n : ℕ} (a : StageMatrix n) : ℂ := Matrix.trace a/Fintype.card (Stage n)

theorem identityAmplification_normalizedTrace (a : Matrix I I ℂ) [Nonempty J] :
    Matrix.trace (identityAmplification (J := J) a)/Fintype.card (I × J) =
      Matrix.trace a/Fintype.card I := by
  rw [identityAmplification_trace,Fintype.card_prod,Nat.cast_mul]
  exact mul_div_mul_right _ _ (by exact_mod_cast Fintype.card_ne_zero (α := J))

theorem step_trace (n : ℕ) (a : StageMatrix n) : stageTrace (step n a)=stageTrace a :=
  identityAmplification_normalizedTrace a

theorem embed_trace {n m : ℕ} (h : n ≤ m) (a : StageMatrix n) :
    stageTrace (embed h a)=stageTrace a := by
  induction h with
  | refl => rw [embed_refl]; rfl
  | @step m h ih =>
    rw [embed_succ h]
    exact (step_trace m (embed h a)).trans ih

def dims (n : ℕ) := Fintype.card (Stage n)

theorem dims_pos (n : ℕ) : 0<dims n := Fintype.card_pos

def coordinates (n : ℕ) : StageMatrix n ≃⋆ₐ[ℂ] CMatrix (dims n) where
  __ := Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin (Stage n))
  map_smul' _ _ := rfl
  map_star' _ := rfl

theorem coordinates_norm (n : ℕ) (a : StageMatrix n) :
    matrixOpNorm (coordinates n a)=‖a‖ := StarAlgEquiv.norm_map _ a

theorem coordinates_trace (n : ℕ) (a : StageMatrix n) :
    normalizedTrace (coordinates n a)=stageTrace a := by
  change Matrix.trace (a.submatrix (Fintype.equivFin (Stage n)).symm
    (Fintype.equivFin (Stage n)).symm)/dims n=stageTrace a
  rw [trace_submatrix_equiv]
  rfl

def stageSequence (n : ℕ) (a : StageMatrix n) : BoundedMatrixSequence dims :=
  ⟨fun k => if h : n ≤ k then coordinates k (embed h a) else 0,⟨‖a‖,norm_nonneg _,by
    intro k
    dsimp only
    split_ifs with h
    · exact le_of_eq ((coordinates_norm k _).trans (embed_norm h a))
    · simpa only [matrixOpNorm_zero] using norm_nonneg a⟩⟩

def sequenceHom (n : ℕ) : StageMatrix n →⋆ₙₐ[ℂ] BoundedMatrixSequence dims where
  toFun := stageSequence n
  map_zero' := by
    apply Subtype.ext; funext k
    change (if h : n ≤ k then coordinates k (embed h 0) else 0)=0
    split_ifs <;> simp
  map_add' a b := by
    apply Subtype.ext; funext k
    change (if h : n ≤ k then coordinates k (embed h (a+b)) else 0)=
      (if h : n ≤ k then coordinates k (embed h a) else 0)+
      (if h : n ≤ k then coordinates k (embed h b) else 0)
    split_ifs <;> simp
  map_mul' a b := by
    apply Subtype.ext; funext k
    change (if h : n ≤ k then coordinates k (embed h (a*b)) else 0)=
      (if h : n ≤ k then coordinates k (embed h a) else 0)*
      (if h : n ≤ k then coordinates k (embed h b) else 0)
    split_ifs <;> simp
  map_smul' z a := by
    apply Subtype.ext; funext k
    change (if h : n ≤ k then coordinates k (embed h (z • a)) else 0)=
      z • (if h : n ≤ k then coordinates k (embed h a) else 0)
    split_ifs <;> simp
  map_star' a := by
    apply Subtype.ext; funext k
    change (if h : n ≤ k then coordinates k (embed h (star a)) else 0)=
      star (if h : n ≤ k then coordinates k (embed h a) else 0)
    by_cases h : n ≤ k
    · rw [dif_pos h,dif_pos h,map_star,map_star]
    · rw [dif_neg h,dif_neg h,star_zero]


end SynchronousBinary.HyperfiniteConstruction
