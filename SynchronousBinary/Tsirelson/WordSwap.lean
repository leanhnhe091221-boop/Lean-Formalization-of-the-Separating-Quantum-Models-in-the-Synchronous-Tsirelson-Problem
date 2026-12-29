import SynchronousBinary.Tsirelson.WordEliminate
import SynchronousBinary.Tsirelson.ScalarTracePaths

/-! Applying the two-corner elimination after a pure-power reduction,
and the exchange of corners between (10.1) and (10.2). -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Finset ScalarTrace

variable {ι : Type*} [DecidableEq ι]

def replaceDiag (D : ι → ℝ) (H : ι → ι → ℝ) (i j : ι) : ℝ :=
  if i = j then D i else H i j

def offDiag (H : ι → ι → ℝ) : ι → ι → ℝ := replaceDiag (fun _ => 0) H

variable (D : Option ι → ℝ) (H N : Option ι → Option ι → ℝ)

/-- With D = pM this is (9.13). With D = Lc and the corners exchanged,
it is the diagonal equation in (10.3). -/
theorem remove_square (hH : ∀ i j, H i j = H j i)
    (hN : ∀ i j, N i j = N j i) (i : ι) :
    cutX (replaceDiag D H) (offDiag N) i i =
      D (some i) + D none - 2 * H (some i) none - 2 * N (some i) none := by
  simp [cutX,cut,offDiag,replaceDiag,hH none (some i),hN none (some i)]
  ring

/-- Both off-diagonal equations in (10.1) and (10.3). -/
theorem remove_cross (i j : ι) (hne : i ≠ j) :
    cutX (replaceDiag D H) (offDiag N) i j =
      H (some i) (some j) - H (some i) none - H none (some j) + D none ∧
    cutY (offDiag N) i j =
      N (some i) (some j) - N (some i) none - N none (some j) := by
  simp [cutX,cutY,cut,offDiag,replaceDiag,hne]


variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [Fintype ι]

/-- Accessing (9.7) in the same notation as (10.2). -/
theorem replaceDiag_score (τ : A →ₗ[ℝ] ℝ) (V : ι → A) (D f : ι → ℝ) (M R : ι → ι → ℝ) :
    cornerScore τ V (replaceDiag D M) (offDiag R) f =
      ∑ i, (f i * τ (X V i) + ∑ j,
        if i = j then D i * τ (X V i ^ 2) else
          M i j * τ (X V i * X V j) + R i j * τ (Y V i * Y V j)) := by
  unfold cornerScore
  refine sum_congr rfl fun i _ => ?_
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [replaceDiag,offDiag,sq]
  · simp [replaceDiag,offDiag,h]

/-- Formula (10.2), with the trace normalized on the new outer corner. -/
theorem corner_swap [StarModule ℝ A] (τ : A →ₗ[ℝ] ℝ)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (V : ι → A) {κ : ℝ} (hκ : 0 < κ)
    (D f : ι → ℝ) (M R : ι → ι → ℝ) :
    cornerScore (κ⁻¹ • τ) (swap κ V) (replaceDiag D R) (offDiag M) (fun i => f i/κ) =
      κ⁻¹ ^ 3 * cornerScore τ V (replaceDiag D M) (offDiag R) f := by
  rw [replaceDiag_score,replaceDiag_score,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add,mul_sum]
  congr 1
  · simp only [LinearMap.smul_apply,smul_eq_mul,(swap_families hκ V i).1,map_smul,
      (trace_moments τ cyc V i i).1]
    ring
  · refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j
      simp only [if_true,LinearMap.smul_apply,smul_eq_mul,(swap_families hκ V i).1,
        sq,smul_mul_assoc,mul_smul_comm,map_smul]
      rw [← sq,← sq,(trace_moments τ cyc V i i).2.1]
      ring
    · simp only [if_neg h,LinearMap.smul_apply,smul_eq_mul,
        fun k => (swap_families hκ V k).1,fun k => (swap_families hκ V k).2,
        smul_mul_assoc,mul_smul_comm,map_smul]
      ring


omit [DecidableEq ι] in
/-- The price of a top coordinate can be set independently. For a label
without a path, any prescribed price can be left at its original value. -/
theorem ell_free {K : Type*} [Fintype K] [DecidableEq K] (r : ℝ) (hr : r ≠ 0)
    (a : ι → K → ℝ) (P : ι → Finset K) (M : ι → ι → ℝ) (f g : ι → ℝ) :
    ∃ f' : ι → ℝ, ∀ i, ((P i).card ≠ 0 → Pure.ell r a P M f' i = g i) ∧
      ((P i).card = 0 → f' i = f i) := by
  refine ⟨f + fun i => (g i - Pure.ell r a P M f i) * r / (P i).card,fun i => ⟨?_,?_⟩⟩
  · intro h
    have hh := Pure.ell_increment r a P M f
      (fun i => (g i - Pure.ell r a P M f i) * r / (P i).card) i
    have hn : ((P i).card : ℝ) ≠ 0 := by exact_mod_cast h
    rw [show ((P i).card : ℝ) * ((g i - Pure.ell r a P M f i) * r / (P i).card) / r =
      g i - Pure.ell r a P M f i by field_simp] at hh
    linarith only [hh]
  · intro h; simp [h]

end SynchronousBinary.Tsirelson.Word
