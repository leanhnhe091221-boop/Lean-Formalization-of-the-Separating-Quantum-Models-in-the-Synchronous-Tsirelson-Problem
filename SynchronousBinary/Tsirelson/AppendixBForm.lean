import SynchronousBinary.Tsirelson.AppendixBSquare

/-! The symmetric quadratic form on the maximal domain and outside estimates. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB.Lattice
open Band
set_option maxHeartbeats 800000

def act (s : ℝ) (x : Vec) : Vec := infinite x - s • x
def q (s : ℝ) (x : Vec) := dot x (act s x)
def off (x : Vec) := fwd 1 edge x + bwd 1 edge x + fwd 2 far x + bwd 2 far x

theorem split_infinite (x : Vec) :
    infinite x = (fun i => zeta i * x i) + off x := by
  ext i
  simp only [off,fwd,bwd,far,infinite,Pi.add_apply]
  ring

theorem act_sm (s r : ℝ) (x : Vec) : act s (r • x) = r • act s x := by
  ext i
  simp only [act,infinite,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring
theorem act_add (s : ℝ) (x y : Vec) : act s (x+y) = act s x + act s y := by
  ext i
  simp only [act,infinite,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring
theorem act_sub (s : ℝ) (x y : Vec) : act s (x-y) = act s x - act s y := by
  ext i
  simp only [act,infinite,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem act_eigen {ω : ℝ} {x : Vec} (h : ∀ i, infinite x i = ω * x i) (s : ℝ) :
    act s x = (ω-s) • x := by
  ext i
  simp [act,h,sub_mul]

variable {x y : Vec}
theorem Sq.off_sq (hx : Sq x) : Sq (off x) :=
  (((hx.fwd_sq 1 edge_le).add (hx.bwd_sq 1 edge_le)).add
    (hx.fwd_sq 2 far_le)).add (hx.bwd_sq 2 far_le)

theorem Domain.infinite_sq (hx : Domain x) : Sq (infinite x) := by
  rw [split_infinite]
  exact hx.2.add hx.1.off_sq

theorem Domain.act_sq (hx : Domain x) (s : ℝ) : Sq (act s x) :=
  hx.infinite_sq.sub (hx.1.sm s)

theorem domain_eigen {ω : ℝ} (hx : Sq x) (he : ∀ i, infinite x i = ω * x i) :
    Domain x := by
  refine ⟨hx, ?_⟩
  have h : infinite x = ω • x := funext he
  rw [split_infinite,←eq_sub_iff_add_eq] at h
  rw [h]
  exact (hx.sm ω).sub hx.off_sq

theorem dot_off (hx : Sq x) (hy : Sq y) :
    dot x (off y) =
      dot x (fwd 1 edge y) + dot y (fwd 1 edge x) +
      dot x (fwd 2 far y) + dot y (fwd 2 far x) := by
  have h₁ := hy.fwd_sq 1 edge_le
  have h₂ := hy.bwd_sq 1 edge_le
  have h₃ := hy.fwd_sq 2 far_le
  have h₄ := hy.bwd_sq 2 far_le
  rw [off,dot_addr hx ((h₁.add h₂).add h₃) h₄,dot_addr hx (h₁.add h₂) h₃,
    dot_addr hx h₁ h₂,dot_bwd,dot_bwd]

theorem dot_act (hx : Domain x) (hy : Domain y) (s : ℝ) :
    dot x (act s y) = dot x (fun i => zeta i * y i) + dot x (off y) - s * dot x y := by
  rw [act,dot_subr hx.1 hy.infinite_sq (hy.1.sm s),dot_smr,split_infinite,
    dot_addr hx.1 hy.2 hy.1.off_sq]

theorem symmetric (hx : Domain x) (hy : Domain y) (s : ℝ) :
    dot x (act s y) = dot y (act s x) := by
  have hz : dot x (fun i => zeta i * y i) = dot y (fun i => zeta i * x i) := by
    apply tsum_congr; intro i; ring
  rw [dot_act hx hy,dot_act hy hx,hz,dot_comm x y,dot_off hx.1 hy.1,dot_off hy.1 hx.1]
  ring

theorem q_add (hx : Domain x) (hy : Domain y) (s : ℝ) :
    q s (x+y) = q s x + q s y + 2 * dot y (act s x) := by
  rw [q,act_add,dot_add hx.1 hy.1 ((hx.act_sq s).add (hy.act_sq s)),
    dot_addr hx.1 (hx.act_sq s) (hy.act_sq s),dot_addr hy.1 (hx.act_sq s) (hy.act_sq s),
    symmetric hx hy]
  unfold q
  ring

theorem q_sub_add (hx : Domain x) (hy : Domain y) (s : ℝ) :
    dot (x-y) (act s (x+y)) = q s x - q s y := by
  rw [act_add,dot_sub hx.1 hy.1 ((hx.act_sq s).add (hy.act_sq s)),
    dot_addr hx.1 (hx.act_sq s) (hy.act_sq s),dot_addr hy.1 (hx.act_sq s) (hy.act_sq s),
    symmetric hx hy]
  unfold q
  ring

theorem off_bound (hx : Sq x) : |dot x (off x)| ≤ 25/4 * len x := by
  rw [dot_off hx hx,abs_le]
  obtain ⟨ha,hb⟩ := abs_le.mp (hx.dot_fwd_le 1 edge_le)
  obtain ⟨hc,hd⟩ := abs_le.mp (hx.dot_fwd_le 2 far_le)
  constructor <;> linarith

def middle (x : Vec) := ∀ i, (i < -48 ∨ 48 ≤ i) → x i = 0
def outer (σ : ℤ) (x : Vec) := ∀ i, x i ≠ 0 →
    (i < -48 ∨ 48 ≤ i) ∧ 0 ≤ (σ:ℝ) * zeta i

theorem zeta_bound {i : ℤ} (hi : i < -48 ∨ 48 ≤ i) :
    95/2 ≤ |zeta i| := by
  have h : (i:ℝ) ≤ -49 ∨ 48 ≤ (i:ℝ) := by
    exact_mod_cast (show i ≤ -49 ∨ 48 ≤ i by omega)
  rw [zeta,le_abs]
  split <;> rcases h with h|h <;> first | left; linarith | right; linarith

theorem outer_bound {σ : ℤ} (hs : σ=1 ∨ σ= -1) (hx : Domain x) (ho : outer σ x)
    {s : ℝ} (hb : |s| ≤ 5) : (36+1/10) * len x ≤ (σ:ℝ) * q s x := by
  have hd : 95/2 * len x ≤ (σ:ℝ) * dot x (fun i => zeta i * x i) := by
    unfold dot len
    rw [←tsum_mul_left,←tsum_mul_left]
    apply (hx.1.summable.mul_left _).tsum_le_tsum _ ((hx.1.pair hx.2).mul_left _)
    intro i
    by_cases h : x i = 0
    · simp [h]
    obtain ⟨hi,he⟩ := ho i h
    have hl : 95/2 ≤ (σ:ℝ)*zeta i := by
      rw [←abs_of_nonneg he,abs_mul,show |(σ:ℝ)| = 1 by rcases hs with rfl|rfl <;> norm_num,
        one_mul]
      exact zeta_bound hi
    convert mul_le_mul_of_nonneg_right hl (sq_nonneg (x i)) using 1
    ring
  have he := len_nonneg x
  obtain ⟨hu,hv⟩ := abs_le.mp (off_bound hx.1)
  obtain ⟨hl,hr⟩ := abs_le.mp hb
  have hl' := mul_le_mul_of_nonneg_right hl he
  have hr' := mul_le_mul_of_nonneg_right hr he
  rw [q,dot_act hx hx,dot_self]
  rcases hs with rfl|rfl <;> norm_num at hd ⊢ <;> linarith

end SynchronousBinary.Tsirelson.AppendixB.Lattice
