import SynchronousBinary.Tsirelson.WordCorner
import SynchronousBinary.Tsirelson.WordField
import SynchronousBinary.Tsirelson.ScalarTraceBound
import Mathlib.Tactic

/-! §9.1. The two coefficients of a spectral perturbation and the
restriction of the second one to the minimizing face. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open ScalarTrace
open scoped BigOperators
set_option maxHeartbeats 1000000

variable {A I : Type*} [Ring A] [Algebra ℝ A]

abbrev ShiftKernel (J : Type*) := J → J → J → J → ℝ

def shiftH (K : ShiftKernel I) (i j : I) := K i i j j

def shiftN [DecidableEq I] (K : ShiftKernel I) (i j : I) :=
  if i = j then 0 else K i j j i

theorem shift_symmetry [DecidableEq I] (K : ShiftKernel I)
    (h : ∀ i j k l, K i j k l = K k l i j) :
    (∀ i j, shiftH K i j = shiftH K j i) ∧ (∀ i j, shiftN K i j = shiftN K j i) ∧
    (∀ i, shiftN K i i = 0) := by
  refine ⟨fun i j => h i i j j, fun i j => ?_, fun i => by simp [shiftN]⟩
  by_cases hij : i = j
  · rw [hij]
  · simp only [shiftN, if_neg hij, if_neg (Ne.symm hij), h i j j i]

variable [Fintype I]

def shiftLinear (τ : A →ₗ[ℝ] ℝ) (c : I → ℝ) (P : Matrix (Option I) (Option I) A) :=
  ∑ i, c i * τ (P (some i) (some i))

def shiftQuadratic (τ : A →ₗ[ℝ] ℝ) (K : ShiftKernel I) (P : Matrix I I A) :=
  ∑ i, ∑ k, ∑ j, ∑ l, K i j k l * τ (P i j * P k l)

def shiftSecond (τ : A →ₗ[ℝ] ℝ) (K : ShiftKernel (Option I)) (f : I → ℝ)
    (P : Matrix (Option I) (Option I) A) := shiftLinear τ f P + shiftQuadratic τ K P

variable [DecidableEq I]

lemma shift_commutator (c : I → ℝ) (L : A) (P : Matrix I I A)
    (hc : Commute (Matrix.diagonal (fun i => c i • (1:A) + L)) P) (a b : I) :
    L * P a b - P a b * L = (c b - c a) • P a b := by
  have he := congrArg (fun X : Matrix I I A => X a b) hc.eq
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at he
  rw [sub_smul]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm]; exact he)

lemma shiftQuadratic_selection (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (K : ShiftKernel I) (c : I → ℝ) (inj : Function.Injective c)
    (gaps : ∀ a b k l, a ≠ b → c a - c b = c k - c l → a = k ∧ b = l)
    (L : A) (P : Matrix I I A)
    (hc : Commute (Matrix.diagonal (fun i => c i • (1:A) + L)) P) :
    shiftQuadratic τ K P = ∑ i, ∑ k,
      (shiftH K i k * τ (P i i * P k k) + shiftN K i k * τ (P i k * P k i)) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have he (j l : I) : K i j k l * τ (P i j * P k l) =
      (if j = i then if l = k then shiftH K i k * τ (P i i * P k k) else 0 else 0) +
      (if j = k then if l = i then shiftN K i k * τ (P i k * P k i) else 0 else 0) := by
    by_cases hd : i = j ∧ k = l
    · obtain ⟨rfl,rfl⟩ := hd
      by_cases hik : i = k <;> simp [shiftH, shiftN, hik]
    by_cases ho : i = l ∧ j = k
    · obtain ⟨rfl,rfl⟩ := ho
      have hne : i ≠ j := fun h => hd ⟨h,h.symm⟩
      simp [shiftN,hne,hne.symm]
    have hz : τ (P i j * P k l) = 0 := by
      by_contra h
      exact (trace_selection τ cyc c inj gaps L P (shift_commutator c L P hc) i j k l h).elim hd ho
    rw [hz,mul_zero]
    split_ifs <;> grind
  simp_rw [he, Finset.sum_add_distrib]
  simp

theorem shiftSecond_selection [StarRing A] (τ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (K : ShiftKernel (Option I)) (f c : I → ℝ)
    (inj : Function.Injective (withRoot 0 c))
    (gaps : ∀ a b k l, a ≠ b →
      withRoot 0 c a - withRoot 0 c b = withRoot 0 c k - withRoot 0 c l → a = k ∧ b = l)
    (L : A) (V : Option I → A)
    (hc : Commute (Matrix.diagonal (fun i => withRoot 0 c i • (1:A) + L)) (blocks V)) :
    shiftSecond τ K f (blocks V) =
      cornerScore τ V (shiftH K) (shiftN K) (fun i => i.elim 0 f) := by
  rw [shiftSecond, shiftQuadratic_selection τ cyc K _ inj gaps L _ hc, cornerScore,
    Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_option]
    simp only [Option.elim_none, zero_mul, zero_add, Option.elim_some]
    rfl
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(trace_moments τ cyc V i j).2.2]
    rfl

end SynchronousBinary.Tsirelson.Word
