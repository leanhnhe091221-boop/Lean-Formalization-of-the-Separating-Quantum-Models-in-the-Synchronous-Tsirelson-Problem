import SynchronousBinary.Tsirelson.AppendixBLimit

/-! The simple eigenline and its quantitative distance from the trial vector. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB.Lattice
open Band
set_option maxHeartbeats 800000

theorem len_add_weighted {x y : Vec} (hx : Sq x) (hy : Sq y) :
    len (x+y) ≤ 5/4 * len x + 5 * len y := by
  have h := len_nonneg (x - (4:ℝ) • y)
  rw [len_sub hx (hy.sm 4),len_sm,dot_smr] at h
  rw [len_add hx hy]
  linarith

variable {a : ℤ} {x y v : Vec} {ω r : ℝ}

structure Mode (a : ℤ) (ω : ℝ) (x : Vec) : Prop where
  dom : Domain x
  unit : len x = 1
  eig : ∀ i, infinite x i = ω*x i
  bound : |ω-center a| ≤ 1/20

theorem Mode.positive (h : Mode a ω x) : 0 < len x := by rw [h.unit]; exact zero_lt_one

theorem Mode.neg (h : Mode a ω x) : Mode a ω (-x) := by
  have he := act_sm ω (-1) x
  rw [act_eigen h.eig,sub_self,zero_smul,smul_zero,neg_one_smul,act,sub_eq_zero] at he
  exact ⟨by simpa using h.dom.sm (-1),by simpa [len] using h.unit,congrFun he,h.bound⟩

theorem Mode.choose_sign (h : Mode a ω x) (v : Vec) :
    ∃ u, Mode a ω u ∧ 0 ≤ dot u v := by
  rcases le_total 0 (dot x v) with h1|h2
  · exact ⟨x,h,h1⟩
  · refine ⟨-x,h.neg,?_⟩
    rw [← neg_one_smul ℝ x,dot_sm,neg_one_mul]
    exact neg_nonneg.mpr h2

theorem Mode.orthogonal (h : Mode a ω x) (hy : Domain y) (ho : dot x y = 0) (s : ℝ) :
    dot x (act s y) = 0 := by
  rw [symmetric h.dom hy,act_eigen h.eig,dot_smr,dot_comm y x,ho,mul_zero]

theorem Mode.isolated (h : Mode a ω x) (ha : Index a) (hy : Sq y) (hne : y ≠ 0)
    (hr : |r - center a| ≤ 1/20) (he : ∀ i, infinite y i = r*y i) : r = ω := by
  have hy' := domain_eigen hy he
  have hort : dot x y ≠ 0 := by
    intro ho
    have hgap := ha.gap h.dom hy' h.positive h.eig h.bound ho hne
    rw [act_eigen he,len_sm] at hgap
    have hb := mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hr.trans (le_abs_self _)))
      (len_nonneg y)
    linarith only [hgap,hb]
  have hc := symmetric h.dom hy' 0
  rw [act_eigen he,act_eigen h.eig,dot_smr,dot_smr,dot_comm y x,sub_zero,sub_zero] at hc
  exact mul_right_cancel₀ hort hc

theorem Mode.reject (h : Mode a ω x) (hv : Sq v) :
    dot x (v - dot x v • x) = 0 := by
  rw [dot_subr h.dom.1 hv (h.dom.1.sm _),dot_smr,dot_self,h.unit,mul_one,sub_self]

theorem Mode.simple (h : Mode a ω x) (ha : Index a) (hy : Sq y)
    (he : ∀ i, infinite y i = ω*y i) : ∃ c : ℝ, ∀ i, y i = c * x i := by
  let z := y - dot x y • x
  suffices hz : z = 0 from ⟨dot x y,congrFun (sub_eq_zero.mp hz)⟩
  by_contra hz
  have hgap := ha.gap h.dom ((domain_eigen hy he).sub (h.dom.sm _))
    h.positive h.eig h.bound (h.reject hy) hz
  have hc : act (center a) z = (ω-center a) • z := by
    unfold z
    rw [act_sub,act_sm,act_eigen he,act_eigen h.eig,smul_sub,smul_comm (dot x y)]
  change len z / 400 < len (act _ z) at hgap
  rw [hc,len_sm] at hgap
  have hb := mul_le_mul_of_nonneg_right (sq_le_sq.mpr (h.bound.trans (le_abs_self _)))
    (len_nonneg z)
  linarith only [hgap,hb]

theorem Mode.gap_at (h : Mode a ω x) (ha : Index a) (hy : Domain y) (ho : dot x y = 0)
    (hr : |r - center a| ≤ 1/100) : len y ≤ 625 * len (act r y) := by
  by_cases hy0 : y = 0
  · rw [hy0,show len 0 = 0 by simp [len]]
    exact mul_nonneg (by norm_num) (len_nonneg _)
  have hgap := ha.gap h.dom hy h.positive h.eig h.bound ho hy0
  have he : act (center a) y = act r y + (r-center a) • y := by
    ext i; simp only [act,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  rw [he] at hgap
  have hle := len_add_weighted (hy.act_sq r) (hy.1.sm (r-center a))
  rw [len_sm] at hle
  have hb := mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hr.trans (le_abs_self _)))
    (len_nonneg y)
  linarith only [hgap,hle,hb]

theorem Mode.projection_estimate (h : Mode a ω x) (ha : Index a) (hv : Domain v)
    (hr : |r - center a| ≤ 1/100) :
    len (v - dot x v • x) ≤ 625 * len (act r v) := by
  let y := v - dot x v • x
  have hy : Domain y := hv.sub (h.dom.sm _)
  have ho : dot x y = 0 := h.reject hv.1
  refine (h.gap_at ha hy ho hr).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have he : act r v = act r y + (dot x v * (ω-r)) • x := by
    unfold y
    rw [act_sub,act_sm,act_eigen h.eig,smul_smul,sub_add_cancel]
  rw [he,len_add (hy.act_sq r) (h.dom.1.sm _),dot_smr,dot_comm _ x,
    h.orthogonal hy ho r,mul_zero,mul_zero,add_zero]
  exact le_add_of_nonneg_right (len_nonneg _)

theorem Mode.trial_distance (h : Mode a ω x) (ha : Index a) (hv : Domain v)
    (hn : len v = 1) (hp : 0 ≤ dot x v) (hr : |r - center a| ≤ 1/100)
    (he : len (act r v) < 1/10^56) :
    len (x-v) < (10:ℝ)⁻¹^50 := by
  have hres := h.projection_estimate ha hv hr
  rw [len_sub hv.1 (h.dom.1.sm _),len_sm,h.unit,hn,dot_smr,dot_comm v x] at hres
  have hbound := len_nonneg (x-v)
  rw [len_sub h.dom.1 hv.1,h.unit,hn] at hbound ⊢
  have hl : dot x v ≤ 1 := by linarith
  have hh := mul_le_mul_of_nonneg_left hl hp
  linarith only [hh,hres,he]
end SynchronousBinary.Tsirelson.AppendixB.Lattice
