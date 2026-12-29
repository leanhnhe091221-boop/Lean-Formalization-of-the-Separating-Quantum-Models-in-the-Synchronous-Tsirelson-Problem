import SynchronousBinary.Tsirelson.GapIndependent
import SynchronousBinary.Tsirelson.GapIndependentField
import SynchronousBinary.Tsirelson.AppendixARank
import Mathlib.Data.Nat.Choose.Sum

/-! Appendix A.1. Independent gaps for every generic physical tuple
in sufficiently large dimensions. The trace identities can equally be
supplied for the rational path representative or any similar matrix. -/
noncomputable section
set_option maxHeartbeats 900000
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Filter
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem translated_powers {A : Matrix ι ι ℝ} {e : ι → ℝ}
    (h : ∀ k : ℕ, (∑ i, e i ^ (k+1)) = (A ^ (k+1)).trace)
    (t : ℝ) (k : ℕ) : (∑ i, (e i + t) ^ k) = ((A + t • (1 : Matrix ι ι ℝ)) ^ k).trace := by
  have hp (l : ℕ) : (∑ i, e i ^ l) = (A ^ l).trace := by
    cases l with
    | zero => simp
    | succ l => exact h l
  have hc : Commute A (t • (1 : Matrix ι ι ℝ)) := (Commute.one_right A).smul_right t
  rw [hc.add_pow,Matrix.trace_sum]
  simp_rw [add_pow (e _) t]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hcast : (↑(k.choose l) : Matrix ι ι ℝ) =
      (k.choose l : ℝ) • (1 : Matrix ι ι ℝ) := by rw [Nat.cast_smul_eq_nsmul,nsmul_one]
  rw [← Finset.sum_mul,← Finset.sum_mul,hp,hcast,smul_pow,one_pow,mul_smul_comm,mul_one,
    mul_smul_comm,mul_one,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem fieldK_axis_eight (idx : ι → ℕ) (n : ℝ) (p : P) (t : ℝ) :
    fieldK idx n (axis p 8 t) = fieldK idx n p + t • (1 : Matrix ι ι ℝ) := by
  have hx : realX n (axis p 8 t) = realX n p := by funext i; simp [realX,realB,axis]
  have hy : realY n (axis p 8 t) = realY n p := by funext i; simp [realY,hx,realB,axis]
  have hh : fieldH idx n (axis p 8 t) = fieldH idx n p := by simp [fieldH,hx,axis]
  have hg : fieldG idx n (axis p 8 t) = fieldG idx n p := by simp [fieldG,hy,axis]
  ext i j
  simp only [fieldK,hh,hg,hx,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul]
  simp [axis]
  split_ifs <;> ring

def pad8 (x : Fin 8 → ℝ) : P :=
  fun i => if hi : i.val < 8 then x ⟨i.val,hi⟩ else 0

theorem pad8_axis (x : Fin 8 → ℝ) (t : ℝ) :
    pad9 (Fin.snoc x t) = axis (pad8 x) 8 t := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [pad9,Fin.snoc_last]
    simp [axis,pad8]
  | cast j =>
    rw [pad9,Fin.snoc_castSucc]
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      simp [axis,pad8]
    | cast j =>
      rw [Fin.snoc_castSucc]
      have h : (8 : Fin 10) ≠ j.castSucc.castSucc := by
        intro hf
        have := congrArg Fin.val hf
        simp at this
        omega
      simp [axis,pad8,h,j.isLt]

theorem independent_gaps_of_minor (idx : ι → ℕ) {n : ℕ} (hn : (n : ℝ) ≠ 0)
    {p : P} (hp : p 9 = 0) (hr : Regular n p) (k : Fin 9 → ℕ)
    (hdet : (Matrix.of (fun l j : Fin 9 => momentJac idx n p l.castSucc (k j))).det ≠ 0)
    {x : Fin 8 → ℝ} (hx : AlgebraicIndependent ℚ x) (e : ι → ℝ) (b : ι)
    (he : ∀ l : ℕ, (∑ i, e i ^ (l+1)) = fieldMoment idx n (pad8 x) l) :
    ∃ f : Option (Fin 8) → ι, f none = b ∧ Function.Injective f ∧
      AlgebraicIndependent ℚ (fun j => e (f (some j)) - e (f none)) := by
  obtain ⟨t,ht⟩ := extend_independent hx
  have hi := independent_moments idx hn hp hr k hdet ht
  have hm (j : Fin 9) : fieldMoment idx n (pad9 (Fin.snoc x t)) (k j) =
      ∑ i, (e i + t) ^ (k j + 1) := by
    rw [pad8_axis, fieldMoment, fieldK_axis_eight]
    exact (translated_powers (A := fieldK idx n (pad8 x)) he t _).symm
  simp_rw [hm] at hi
  exact independent_gaps_of_moments e b t (fun j => k j + 1) hi

/-- The full-rank theorem supplies the minor uniformly before choosing
the physical parameters, the root labeling and the base point. -/
theorem eventual_independent_gaps_at :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin 8 → ℝ, AlgebraicIndependent ℚ x →
      ∀ e : Fin n → ℝ, (∀ k : ℕ, (∑ i, e i ^ (k+1)) =
        fieldMoment Fin.val (ι := Fin n) n (pad8 x) k) →
      ∀ b : Fin n, ∃ f : Option (Fin 8) → Fin n, f none = b ∧ Function.Injective f ∧
        AlgebraicIndependent ℚ (fun j => e (f (some j)) - e (f none)) := by
  filter_upwards [eventual_full_minor,eventually_gt_atTop 0] with n h hn
  obtain ⟨p,_,hp,hr,k,hdet⟩ := h
  exact fun _ hx e he b => independent_gaps_of_minor Fin.val (Nat.cast_ne_zero.mpr hn.ne')
    hp hr k hdet hx e b he

theorem eventual_independent_gaps :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin 8 → ℝ, AlgebraicIndependent ℚ x →
      ∀ e : Fin n → ℝ, (∀ k : ℕ, (∑ i, e i ^ (k+1)) =
        fieldMoment Fin.val (ι := Fin n) n
          (fun i => if hi : i.val < 8 then x ⟨i.val,hi⟩ else 0) k) →
      ∃ f : Option (Fin 8) → Fin n, Function.Injective f ∧
        AlgebraicIndependent ℚ (fun j => e (f (some j)) - e (f none)) := by
  filter_upwards [eventual_independent_gaps_at,eventually_gt_atTop 0] with n h hn
  intro x hx e he
  obtain ⟨f,_,hf,hg⟩ := h x hx e he ⟨0,hn⟩
  exact ⟨f,hf,hg⟩

end SynchronousBinary.Tsirelson.AppendixA
