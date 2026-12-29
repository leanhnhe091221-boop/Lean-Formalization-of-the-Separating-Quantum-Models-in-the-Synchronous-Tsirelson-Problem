import SynchronousBinary.Tsirelson.AppendixAWindow
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Logic.Equiv.Fin.Basic

/-! Appendix A.1. A full-rank moment Jacobian in every sufficiently
large dimension. The proof does not require odd parity. Its input is
the ten-site certificate and its only exceptional sets are finite. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Filter
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
theorem pair_relabel (e : ι ≃ κ) (idx : κ → ℕ) (r s : ℝ) (w : ℕ → ℝ) (parity : ℕ) :
    realPair (idx ∘ e) r s w parity = (realPair idx r s w parity).submatrix e e := by
  ext i j
  simp [realPair]

theorem field_relabel (e : ι ≃ κ) (idx : κ → ℕ) (d : ℝ) (p : P) :
    fieldK (idx ∘ e) d p = (fieldK idx d p).submatrix e e := by
  ext i j
  simp [fieldK,fieldG,fieldH,pair_relabel]

theorem moment_relabel (e : ι ≃ κ) (idx : κ → ℕ) (d : ℝ) (p : P) (k : ℕ) :
    fieldMoment (idx ∘ e) d p k = fieldMoment idx d p k := by
  have hp (M : Matrix κ κ ℝ) (k : ℕ) : M.submatrix e e ^ k = (M^k).submatrix e e := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, submatrix_mul_equiv, pow_succ]
  rw [fieldMoment,fieldMoment,field_relabel,hp]
  exact e.sum_comp (fun i => (fieldK idx d p ^ (k+1)) i i)

theorem jac_relabel (n : ℕ) (d : ℝ) (p : P) (l : Site) :
    momentJac (siteIdx (n := n)) d p l = momentJac (Fin.val : Fin (10+n) → ℕ) d p l := by
  have h : siteIdx (n := n) = (Fin.val : Fin (10+n) → ℕ) ∘ finSumFinEquiv := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => simp [siteIdx,Nat.add_comm]
  rw [h]
  funext k
  simp only [momentJac,moment_relabel]

theorem eventual_full_rank :
    ∀ᶠ n : ℕ in atTop, ∃ p : P, p 8 = 0 ∧ p 9 = 0 ∧ Regular n p ∧
      LinearIndependent ℝ (fun l : Fin 9 => momentJac (Fin.val : Fin n → ℕ) n p l.castSucc) := by
  filter_upwards [eventual_window_rank,eventually_ge_atTop 10] with n h hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hd : ((10+m:ℕ):ℝ) ≠ 0 := by positivity
  obtain ⟨e,he,hs⟩ := (h.and (path_sep m hd)).exists
  refine ⟨test (10+m:ℕ) e,rfl,rfl,test_regular hd e,?_⟩
  simpa only [jac_relabel] using path_independent hd e he hs

/-- Restriction to finitely many moment coordinates preserves row rank
when the corresponding columns span the column space. -/
theorem finite_minor {m : ℕ} {v : Fin m → ℕ → ℝ} (h : LinearIndependent ℝ v) :
    ∃ k : Fin m → ℕ, (Matrix.of (fun l j : Fin m => v l (k j))).det ≠ 0 := by
  classical
  let w : ℕ → Fin m → ℝ := fun i j => v j i
  obtain ⟨J,a,_,hspan,hcol⟩ := exists_linearIndependent' ℝ w
  have : Finite J := hcol.finite
  let := Fintype.ofFinite J
  have hr : LinearIndependent ℝ (fun i : Fin m => fun j : J => v i (a j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp h c
    have hs (x : Fin m → ℝ) (hx : x ∈ Submodule.span ℝ (Set.range w)) :
        (∑ i, c i * x i) = 0 := by
      rw [← hspan] at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j,rfl⟩ := hx
        simpa only [w,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] using congrFun hc j
      | zero => simp
      | add x y _ _ hx hy => simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hx,hy,zero_add]
      | smul r x _ hx =>
        simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (c _) r,← Finset.mul_sum,hx,mul_zero]
    ext i
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    exact hs (w i) (Submodule.subset_span (Set.mem_range_self _))
  have hn : Fintype.card (Fin m) ≤ Fintype.card J := by
    simpa only [Module.finrank_fintype_fun_eq_card] using hr.fintype_card_le_finrank
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hn
  refine ⟨a ∘ e, ?_⟩
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_cols_iff_isUnit]
  exact hcol.comp e e.injective

/-- Full rank of nine ordinary trace powers in the eight field
coordinates and the common scalar translation. -/
theorem eventual_full_minor :
    ∀ᶠ n : ℕ in atTop, ∃ p : P, p 8 = 0 ∧ p 9 = 0 ∧ Regular n p ∧
      ∃ k : Fin 9 → ℕ,
        (Matrix.of (fun l j : Fin 9 => momentJac Fin.val (ι := Fin n) n p l.castSucc (k j))).det ≠ 0 := by
  filter_upwards [eventual_full_rank] with n hn
  obtain ⟨p,h8,h9,hr,h⟩ := hn
  exact ⟨p,h8,h9,hr,finite_minor h⟩

end SynchronousBinary.Tsirelson.AppendixA
