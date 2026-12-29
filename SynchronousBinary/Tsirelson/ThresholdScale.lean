import SynchronousBinary.Tsirelson.AppendixAArrays
/-! Simple, continuously labeled orthonormal eigenframes under local scaling. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
namespace SynchronousBinary.Tsirelson.Threshold
open Filter _root_.SynchronousBinary.Tsirelson.Word
open scoped Topology
namespace Physical

open Matrix Rigid
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

/-- The transition matrix of two ordered orthogonal eigenbases intertwines
the two diagonal matrices. -/
lemma transition (A V W : Rigid.Mat n) (r s : Site n → ℝ) (t : ℝ)
    (hV : Vᵀ * V = 1) (hr : A * V = V * diagonal r)
    (hs : (t • A) * W = W * diagonal s) (i j : Site n) :
    (t * r i - s j) * (Vᵀ * W) i j = 0 := by
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have hd : (t • diagonal r) * (Vᵀ * W) = (Vᵀ * W) * diagonal s := by
    calc
      _ = (Vᵀ * V) * ((t • diagonal r) * (Vᵀ * W)) := by rw [hV, one_mul]
      _ = Vᵀ * ((t • (A*V)) * (Vᵀ * W)) := by
        rw [hr]
        simp only [Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul]
      _ = Vᵀ * ((t • A) * W) := by
        rw [← Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV', one_mul]
      _ = _ := by rw [hs, Matrix.mul_assoc]
  have h := congrArg (fun X : Rigid.Mat n => X i j) hd
  simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, diagonal_mul, mul_diagonal] at h
  linear_combination h

lemma same_frame (A V W : Rigid.Mat n) (r s : Site n → ℝ) {t : ℝ} (ht : t ≠ 0)
    (hinj : Function.Injective r) (hV : Vᵀ * V = 1) (hW : Wᵀ * W = 1)
    (hr : A * V = V * diagonal r) (hs : (t • A) * W = W * diagonal s)
    (hp : ∀ i, 0 < (Vᵀ * W) i i) : s = t • r ∧ W = V := by
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have he (i) : t * r i = s i := sub_eq_zero.mp
    ((mul_eq_zero.mp (transition A V W r s t hV hr hs i i)).resolve_right (hp i).ne')
  refine ⟨funext fun i => (he i).symm,?_⟩
  let d := fun i => (Vᵀ * W) i i
  have hd : Vᵀ * W = diagonal d := by
    ext i j
    by_cases h : i = j
    · subst j
      exact (diagonal_apply_eq _ _).symm
    rw [diagonal_apply_ne _ h]
    refine (mul_eq_zero.mp (transition A V W r s t hV hr hs i j)).resolve_left ?_
    rw [← he]
    exact sub_ne_zero.mpr (mt (mul_left_cancel₀ ht) (hinj.ne h))
  have hone : (Vᵀ * W)ᵀ * (Vᵀ * W) = 1 := by
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc V,hV',
      one_mul,hW]
  rw [hd,diagonal_transpose] at hone
  have hde : diagonal d = (1 : Rigid.Mat n) := by
    ext i j
    by_cases h : i = j
    · subst j
      have h := congrArg (fun X : Rigid.Mat n => X i i) hone
      simp only [diagonal_mul,diagonal_apply_eq,one_apply_eq] at h
      rw [diagonal_apply_eq,one_apply_eq]
      have pos : 0 < d i := hp i
      nlinarith
    · rw [diagonal_apply_ne _ h, one_apply_ne h]
  rw [hde] at hd
  calc
    W = V * (Vᵀ * W) := by rw [← Matrix.mul_assoc,hV',one_mul]
    _ = V := by rw [hd,mul_one]

/-- Simplicity fixes the ordering. Continuity fixes the signs. -/
theorem scale_frame (A : Rigid.Mat n) (V : ℝ → Rigid.Mat n) (r : ℝ → Site n → ℝ)
    (hv : ContinuousAt V 1) (hi : Function.Injective (r 1))
    (he : ∀ᶠ t in 𝓝 (1:ℝ), (V t)ᵀ * V t = 1 ∧ (t • A) * V t = V t * diagonal (r t)) :
    ∀ᶠ t in 𝓝 (1:ℝ), r t = t • r 1 ∧ V t = V 1 := by
  obtain ⟨ho,hr⟩ := he.self_of_nhds
  rw [one_smul] at hr
  have hp : ∀ᶠ t in 𝓝 (1:ℝ), ∀ i, 0 < ((V 1)ᵀ * V t) i i := by
    refine eventually_all.mpr fun i => ?_
    have hc : ContinuousAt (fun t => ((V 1)ᵀ * V t) i i) 1 :=
      (continuous_apply_apply i i).continuousAt.comp (continuousAt_const.mul hv)
    exact hc.eventually_const_lt (by dsimp only; rw [ho,one_apply_eq]; exact zero_lt_one)
  filter_upwards [he, hp, eventually_ne_nhds (show (1:ℝ) ≠ 0 by norm_num)]
    with t ⟨ht,ht'⟩ hp' hn
  exact same_frame A (V 1) (V t) (r 1) (r t) hn hi ho ht hr ht' hp'

end Physical
end SynchronousBinary.Tsirelson.Threshold
