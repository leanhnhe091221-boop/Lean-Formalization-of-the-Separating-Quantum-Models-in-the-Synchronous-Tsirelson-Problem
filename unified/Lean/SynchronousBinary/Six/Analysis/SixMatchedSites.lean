import SynchronousBinary.Six.Geometry.SixPairedPlanes
import SynchronousBinary.Six.Geometry.SixFiveRows
import SynchronousBinary.Six.Pencils.SixPencilObstruction
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Matrix.Block

/-! The `2K−1` coordinate space in `front.tex`. The horizontal sites are `Option I`,
with one root; the vertical sites are exactly `I`. A horizontal permutation changes
only the matching, never the common vertical coordinates. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Front
open Matrix
open scoped ComplexOrder

abbrev Site (I : Type*) := Option I ⊕ I
abbrev Planes (I : Type*) := Unit ⊕ (Fin 2 × I)

/-- Carry the unpaired site and the 2-by-2 planes to the physical coordinates. -/
def layout {I : Type*} (π : Option I ≃ Option I) : Planes I ≃ Site I where
  toFun := Sum.elim (fun _ => .inl (π none)) (fun ⟨r,i⟩ => if r=0 then .inl (π (some i)) else .inr i)
  invFun := Sum.elim (fun h => match π.symm h with | none => .inl () | some i => .inr (0,i)) (fun i => .inr (1,i))
  left_inv := by rintro (a|⟨r,i⟩); cases a; simp; fin_cases r <;> simp
  right_inv := by
    rintro (h|i)
    · dsimp; cases eq : π.symm h with
      | none => simpa using congrArg (Sum.inl (β:=I)) ((congrArg π eq).symm.trans (π.apply_symm_apply h))
      | some i => simpa using congrArg (Sum.inl (β:=I)) ((congrArg π eq).symm.trans (π.apply_symm_apply h))
    · simp

variable {I A : Type*} [Fintype I] [DecidableEq I] [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

abbrev PlaneAlgebra (I A : Type*) [Ring A] := A × (I → Matrix (Fin 2) (Fin 2) A)

private def rootMat (z : A) : Matrix Unit Unit A := Matrix.scalar Unit z

private def raw (q : PlaneAlgebra I A) : Matrix (Planes I) (Planes I) A :=
  fromBlocks (rootMat q.1) 0 0 (blockDiagonal q.2)

omit [Fintype I] [StarRing A] [Algebra ℝ A] [StarModule ℝ A] in
private lemma raw_one : raw (1 : PlaneAlgebra I A) = 1 := by
  change fromBlocks (Matrix.scalar Unit 1) 0 0 (blockDiagonal (1 : I → Matrix (Fin 2) (Fin 2) A)) = _
  rw [map_one,blockDiagonal_one,fromBlocks_one]

private def assemble : PlaneAlgebra I A →⋆ₐ[ℝ] Matrix (Planes I) (Planes I) A where
  toFun := raw
  map_zero' := by simp [raw,rootMat]
  map_one' := raw_one
  map_add' a b := by simp [raw,rootMat,fromBlocks_add,blockDiagonal_add]
  map_mul' a b := by
    simp [raw,rootMat,fromBlocks_multiply]
    exact (blockDiagonalRingHom (Fin 2) I A).map_mul a.2 b.2
  map_star' a := by
    change fromBlocks _ _ _ _ = (fromBlocks _ _ _ _)ᴴ
    rw [fromBlocks_conjTranspose]; simp [rootMat,Matrix.scalar,diagonal_conjTranspose,Pi.star_def,Matrix.star_eq_conjTranspose]
  commutes' r := by
    have sm (a : PlaneAlgebra I A) : raw (r • a) = r • raw a := by
      change fromBlocks (rootMat (r • a.1)) 0 0 (blockDiagonal (r • a.2)) = _
      have rt : rootMat (r • a.1) = r • rootMat a.1 := by ext i j; cases i; cases j; rfl
      rw [raw,fromBlocks_smul,rt,blockDiagonal_smul,smul_zero,smul_zero]
    change raw _ = _
    rw [Algebra.algebraMap_eq_smul_one,sm,raw_one,Algebra.algebraMap_eq_smul_one]

private def rearrange (π : Option I ≃ Option I) : Matrix (Planes I) (Planes I) A →⋆ₐ[ℝ] Matrix (Site I) (Site I) A where
  __ := (Matrix.reindexAlgEquiv ℝ A (layout π)).toAlgHom
  map_star' _ := rfl

def place (π : Option I ≃ Option I) : PlaneAlgebra I A →⋆ₐ[ℝ] Matrix (Site I) (Site I) A := (rearrange π).comp assemble

omit [StarModule ℝ A] in
@[simp] theorem place_entry (π : Option I ≃ Option I) (q : PlaneAlgebra I A) (a b : Planes I) :
    place π q (layout π a) (layout π b) = raw q a b := by
  change raw q ((layout π).symm (layout π a)) ((layout π).symm (layout π b)) = _; simp

/-- A diagonal on the horizontal space, extended by zero on the vertical space. -/
def horizontal (x : Option I → A) : Matrix (Site I) (Site I) A := diagonal (Sum.elim x (fun _ => 0))
def vertical (x : I → A) : Matrix (Site I) (Site I) A := diagonal (Sum.elim (fun _ => 0) x)

def level (x : I → A) : Option I → A | none => 1 | some i => x i

omit [Fintype I] [StarRing A] [Algebra ℝ A] [StarModule ℝ A] in
private lemma raw_diag (z : A) (x : I → A) :
    raw (z,fun i => diag2 (x i)) = diagonal (fun k : Planes I => match k with
      | .inl _ => z | .inr (b,i) => if b=0 then x i else -x i) := by
  ext p q
  rcases p with j|⟨u,i⟩ <;> rcases q with k|⟨v,l⟩
  · cases j; cases k; simp [raw,rootMat,scalar]
  · simp [raw,fromBlocks,diagonal]
  · simp [raw,fromBlocks,diagonal]
  · fin_cases u <;> fin_cases v <;> by_cases e : i=l <;> simp [raw,fromBlocks,blockDiagonal_apply,diagonal,diag2,e]

omit [StarModule ℝ A] in
/-- The two rows of the tilted matching see the same vertical levels and just
permute the horizontal levels. -/
theorem place_levels (π : Option I ≃ Option I) (x : I → A) :
    place π (1,fun i => diag2 (x i)) = horizontal (level x ∘ π.symm) - vertical x := by
  ext i j
  obtain ⟨u,rfl⟩ := (layout π).surjective i
  obtain ⟨v,rfl⟩ := (layout π).surjective j
  rw [place_entry,raw_diag]
  by_cases e : u=v
  · subst v; rcases u with j|⟨k,i⟩
    · cases j; simp [horizontal,vertical,layout,level]
    · fin_cases k <;> simp [horizontal,vertical,layout,level]
  · have n := (layout π).injective.ne e
    simp [horizontal,vertical,diagonal,e,n]

omit [StarModule ℝ A] in
lemma place_diagonal_sum (τ : A →ₗ[ℝ] ℝ) (π : Option I ≃ Option I) (r : A) (X : I → Matrix (Fin 2) (Fin 2) A) :
    (∑ i,τ (place π (r,X) i i)) = τ r + ∑ j, (τ (X j 0 0)+τ (X j 1 1)) := by
  rw [← (layout π).sum_comp (fun i => τ (place π (r,X) i i)), Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,place_entry,Fintype.sum_unique,← Finset.sum_add_distrib]
  change τ r + ∑ j, (τ (blockDiagonal X (0,j) (0,j))+τ (blockDiagonal X (1,j) (1,j))) = _
  simp only [blockDiagonal_apply_eq]

omit [StarModule ℝ A] in
/-- Simultaneous placement of independent horizontal and vertical diagonals. -/
theorem place_diags (π : Option I ≃ Option I) (h : Option I → A) (y : I → A) :
    place π (h none,fun i => !![h (some i),0;0,y i])=horizontal (h ∘ π.symm)+vertical y := by
  have rawD : raw (h none,fun i => !![h (some i),0;0,y i])=diagonal (fun k : Planes I => match k with
      | .inl _ => h none | .inr (b,i) => if b=0 then h (some i) else y i) := by
    ext p q
    rcases p with j|⟨u,i⟩ <;> rcases q with k|⟨v,l⟩
    · cases j; cases k; simp [raw,rootMat,scalar]
    · simp [raw,fromBlocks,diagonal]
    · simp [raw,fromBlocks,diagonal]
    · fin_cases u <;> fin_cases v <;> by_cases e : i=l <;> simp [raw,fromBlocks,blockDiagonal_apply,diagonal,e]
  ext i j
  obtain ⟨u,rfl⟩ := (layout π).surjective i
  obtain ⟨v,rfl⟩ := (layout π).surjective j
  rw [place_entry,rawD]
  by_cases e : u=v
  · subst v; rcases u with j|⟨k,i⟩
    · cases j; simp [horizontal,vertical,layout]
    · fin_cases k <;> simp [horizontal,vertical,layout]
  · have n := (layout π).injective.ne e
    simp [horizontal,vertical,diagonal,e,n]

end SynchronousBinary.Six.Front
