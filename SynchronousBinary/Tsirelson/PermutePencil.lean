import SynchronousBinary.Tsirelson.PermuteReflection
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The three off-diagonal coefficients are indeterminates over the
field containing the diagonal and the two reflection matrices. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open Polynomial Matrix
set_option maxHeartbeats 2000000

abbrev Parameters (F : Type*) [Field F] := MvPolynomial (Fin 3) F

def line (F : Type*) [Field F] (i : Fin 3) : Parameters F →+* F[X] :=
  MvPolynomial.eval₂Hom C (fun j => if j = i then X else 0)

def origin (F : Type*) [Field F] : Parameters F →+* F := MvPolynomial.eval 0

theorem line_onto (F : Type*) [Field F] (i : Fin 3) : Function.Surjective (line F i) := by
  let s : F[X] →+* Parameters F := eval₂RingHom MvPolynomial.C (MvPolynomial.X i)
  have hs : (line F i).comp s = RingHom.id _ := by
    ext <;> simp [line,s]
  exact fun P => ⟨s P,RingHom.congr_fun hs P⟩

theorem line_ker (F : Type*) [Field F] (i : Fin 3) :
    RingHom.ker (line F i) ≤ RingHom.ker (origin F) := by
  have he : (evalRingHom 0).comp (line F i) = origin F := by
    ext x <;> simp [line,origin]
    split <;> simp
  intro x hx
  rw [← he,RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]

variable {n : ℕ} {J J' : Type*} [Fintype J] [Fintype J']
    {a b : J → Fin (n+1)} {a' b' : J' → Fin (n+1)}
    {D : Fin (n+1) → ℝ} {H G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}

theorem real_full_fix_pencil (E : Reflection D H a b) (E' : Reflection D G a' b')
    (hc : ∀ k : Fin n, (∃ j, a j = k.castSucc ∧ b j = k.succ) ∨
      (∃ j, a' j = k.castSucc ∧ b' j = k.succ))
    (hd : Function.Injective D)
    (F : IntermediateField ℚ ℝ) (hD : ∀ i, D i ∈ F)
    (hH : ∀ i j, H i j ∈ F) (hG : ∀ i j, G i j ∈ F)
    (t : Fin 3 → ℝ) (ht : AlgebraicIndependent F t)
    (r : Fin (n+1) → ℝ)
    (hp : (diagonal D + t 0 • H + t 1 • G + t 2 • (H*G + G*H)).charpoly =
      ∏ i, (X - C (r i))) : RealFullFix ((F : Set ℝ) ∪ Set.range t) r := by
  let d := fun i => (⟨D i,hD i⟩ : F)
  let h := fun i j => (⟨H i j,hH i j⟩ : F)
  let g := fun i j => (⟨G i j,hG i j⟩ : F)
  have hm (i j) : (H*G + G*H) i j ∈ F := by
    simp only [Matrix.add_apply,Matrix.mul_apply]
    exact F.add_mem (F.sum_mem fun k _ => F.mul_mem (hH i k) (hG k j))
      (F.sum_mem fun k _ => F.mul_mem (hG i k) (hH k j))
  let m := fun i j => (⟨(H*G + G*H) i j,hm i j⟩ : F)
  let M : Matrix (Fin (n+1)) (Fin (n+1)) (Parameters F) := Matrix.of fun i j =>
    MvPolynomial.C (if i = j then d i else 0) +
      MvPolynomial.C (h i j) * MvPolynomial.X 0 +
      MvPolynomial.C (g i j) * MvPolynomial.X 1 +
      MvPolynomial.C (m i j) * MvPolynomial.X 2
  have h1 (i j) : ((line F 0) (M i j)).map (algebraMap F ℝ) =
      C (if i = j then D i else 0) + C (H i j) * X := by
    simp [line,M,h,d,apply_ite]
  have h2 (i j) : ((line F 1) (M i j)).map (algebraMap F ℝ) =
      C (if i = j then D i else 0) + C (G i j) * X := by
    simp [line,M,g,d,apply_ite]
  have h0 : (origin F).mapMatrix M = diagonal d := by
    ext i j
    simp [M,origin,diagonal_apply]
  have hi : Function.Injective d := fun _ _ he => hd (congrArg Subtype.val he)
  let f := (MvPolynomial.aeval (R := F) t).toRingHom
  have hf : Function.Injective f := algebraicIndependent_iff_injective_aeval.mp ht
  have hiT : (F : Set ℝ) ∪ Set.range t ⊆ Set.range f := by
    rintro y (hy | ⟨i,rfl⟩)
    · exact ⟨MvPolynomial.C (⟨y,hy⟩ : F),by simp [f]⟩
    · exact ⟨MvPolynomial.X i,by simp [f]⟩
  apply RealFullFix.mono _ hiT
  apply real_full_fix_of_axes (E.axis M _ (line_onto F 0) _ h1)
    (E'.axis M _ (line_onto F 1) _ h2) hc (origin F) d h0 hi
    (line_ker F 0) (line_ker F 1) f hf r
  have he : f.mapMatrix M = diagonal D + t 0 • H + t 1 • G + t 2 • (H*G + G*H) := by
    ext i j
    simp [M,f,d,h,g,m,diagonal_apply,smul_eq_mul,mul_comm,add_mul,apply_ite]
  rw [he,hp]

theorem real_full_pencil (E : Reflection D H a b) (E' : Reflection D G a' b')
    (hc : ∀ k : Fin n, (∃ j, a j = k.castSucc ∧ b j = k.succ) ∨
      (∃ j, a' j = k.castSucc ∧ b' j = k.succ))
    (hd : Function.Injective D)
    (F : IntermediateField ℚ ℝ) (hD : ∀ i, D i ∈ F)
    (hH : ∀ i j, H i j ∈ F) (hG : ∀ i j, G i j ∈ F)
    (t : Fin 3 → ℝ) (ht : AlgebraicIndependent F t)
    (r : Fin (n+1) → ℝ)
    (hp : (diagonal D + t 0 • H + t 1 • G + t 2 • (H*G + G*H)).charpoly =
      ∏ i, (X - C (r i))) : RealFull r := by
  exact (real_full_fix_pencil E E' hc hd F hD hH hG t ht r hp).forget

end SynchronousBinary.Tsirelson.Permute
