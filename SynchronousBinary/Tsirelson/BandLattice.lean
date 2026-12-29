import SynchronousBinary.Tsirelson.BandInfinite
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

/-! A real-variable substitute for the Fourier calculation of Lemma 14.1.
The translates of a unit eigenvector are pairwise orthogonal. Bessel's
inequality is sharp on every coordinate vector, hence they are complete. -/
noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.Band.Lattice
open scoped RealInnerProductSpace lp

abbrev Vec := ℓ²(ℤ,ℝ)

theorem square_iff (x : ℤ → ℝ) :
    Memℓp x 2 ↔ Summable (fun i => x i ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)]
  simp [Real.norm_eq_abs]

theorem square_sum (x : Vec) : HasSum (fun i => x i ^ 2) (‖x‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using
    (lp.hasSum_inner (𝕜 := ℝ) x x)

def move (x : Vec) (k : ℤ) : Vec := ⟨fun i => x (i+k),
  (square_iff _).mpr ((Equiv.addRight k).summable_iff.mpr (square_sum x).summable)⟩

@[simp] theorem move_apply (x : Vec) (k i : ℤ) : move x k i = x (i+k) := rfl

@[simp] theorem move_norm (x : Vec) (k : ℤ) : ‖move x k‖ = ‖x‖ := by
  have h : ‖move x k‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← (square_sum _).tsum_eq,← (square_sum x).tsum_eq]
    exact (Equiv.addRight k).tsum_eq (fun i => x i ^ 2)
  nlinarith [norm_nonneg (move x k),norm_nonneg x]

def Eqn (a b c : ℝ) (x : ℤ → ℝ) : Prop :=
  ∀ i : ℤ, (a * i + b) * x i + c * (x (i-1) + x (i+1)) = 0

variable {a b c d : ℝ} {x y : Vec}

theorem Eqn.shift (hx : Eqn a b c x) (k : ℤ) :
    Eqn a (b+a*k) c (move x k) := by
  intro i
  simp only [move_apply,show i-1+k=i+k-1 by omega,show i+1+k=i+k+1 by omega]
  have h := hx (i+k)
  push_cast at h
  linear_combination h

theorem motion (u v : Vec) (k : ℤ) : ⟪move u k,v⟫ = ⟪u,move v (-k)⟫ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum,← (Equiv.addRight k).tsum_eq
    (fun i => ⟪u i,move v (-k) i⟫)]
  simp

theorem Eqn.orth (hx : Eqn a b c x) (hy : Eqn a d c y) (hb : b ≠ d) :
    ⟪x,y⟫ = 0 := by
  have h := (((lp.hasSum_inner (𝕜 := ℝ) x y).mul_left (b-d)).add
    ((((lp.hasSum_inner (𝕜 := ℝ) (move x (-1)) y).add
      (lp.hasSum_inner (𝕜 := ℝ) (move x 1) y)).sub
      ((lp.hasSum_inner (𝕜 := ℝ) x (move y (-1))).add
       (lp.hasSum_inner (𝕜 := ℝ) x (move y 1)))).mul_left c))
  have he : HasSum (fun _ : ℤ => (0:ℝ))
      ((b-d) * ⟪x,y⟫ + c * ((⟪move x (-1),y⟫ + ⟪move x 1,y⟫) -
        (⟪x,move y (-1)⟫ + ⟪x,move y 1⟫))) := by
    apply h.congr_fun
    intro i
    simp only [Real.inner_apply,move_apply,← sub_eq_add_neg]
    linear_combination x i * hy i - y i * hx i
  have hz := he.unique hasSum_zero
  rw [motion,motion,neg_neg,add_comm ⟪x,move y 1⟫,sub_self,mul_zero,add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hb)

theorem Eqn.orthonormal (hx : Eqn a b c x) (ha : a ≠ 0) (hn : ‖x‖ = 1) :
    Orthonormal ℝ (move x) := by
  rw [orthonormal_iff_ite]
  intro i j
  split
  · rename_i h; subst j; simp [hn]
  · rename_i h
    refine (hx.shift i).orth (hx.shift j) ?_
    intro he
    exact h (by exact_mod_cast (mul_left_cancel₀ ha (add_left_cancel he)))


theorem complete (hx : Orthonormal ℝ (move x))
    (hy : ∀ k, ⟪move x k,y⟫ = 0) : y = 0 := by
  by_contra h
  have hn := norm_pos_iff.mpr h
  have hx' : ‖x‖ = 1 := by simpa using hx.1 0
  apply h
  apply lp.ext
  funext j
  let t := y j / ‖y‖ ^ 2
  let z : Vec := lp.single 2 j 1
  have e : ∀ k, ⟪move x k,z - t • y⟫ = x (k+j) := by
    intro k
    rw [inner_sub_right,real_inner_smul_right,hy]
    simp [z,lp.inner_single_right,add_comm j k]
  have hB := hx.tsum_inner_products_le (z - t • y)
  simp only [e,Real.norm_eq_abs,sq_abs] at hB
  have hsum : ∑' i : ℤ, x (i+j) ^ 2 = ‖x‖ ^ 2 := ((Equiv.addRight j).tsum_eq (fun i => x i ^ 2)).trans (square_sum _).tsum_eq
  rw [hsum,hx',
    norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hB
  have he : ⟪z,y⟫ = y j := by simp [z,lp.inner_single_left,Real.inner_apply]
  have hz : ‖z‖ = 1 := by simp [z,lp.norm_single (by norm_num : (0:ENNReal) < 2)]
  rw [hz,he] at hB
  unfold t at hB
  field_simp at hB
  change y j = 0
  nlinarith


theorem Eqn.unique (hx : Eqn a b c x) (ha : a ≠ 0) (hn : ‖x‖ = 1) (hy : Eqn a b c y) :
    ∃ s : ℝ, ∀ i, y i = s * x i := by
  have ho := hx.orthonormal ha hn
  have h : y - ⟪x,y⟫ • x = 0 := by
    apply complete ho
    intro k
    rw [inner_sub_right,real_inner_smul_right]
    by_cases hk : k = 0
    · subst k
      have h0 : move x 0 = x := lp.ext (funext fun i => by simp)
      rw [h0,real_inner_self_eq_norm_sq,hn]
      ring
    · have hb : b + a*k ≠ b := by
        intro he
        exact mul_ne_zero ha (by exact_mod_cast hk : (k:ℝ) ≠ 0) (add_eq_left.mp he)
      rw [(hx.shift k).orth hx hb,(hx.shift k).orth hy hb]
      ring
  refine ⟨⟪x,y⟫,?_⟩
  intro i
  exact congrArg (fun z : Vec => z i) (sub_eq_zero.mp h)

theorem Eqn.spectrum (hx : Eqn a 0 c x) (ha : a ≠ 0) (hn : ‖x‖ = 1) (hy : Eqn a b c y)
    (hb : ∀ k : ℤ, a * k ≠ b) : y = 0 := by
  apply complete (hx.orthonormal ha hn)
  intro k
  exact (hx.shift k).orth hy (by simpa using hb k)

end SynchronousBinary.Tsirelson.Band.Lattice

