import SynchronousBinary.Tsirelson.BandGeometry

/-! Uniform control of the two tails from a bounded inhomogeneous equation. -/
noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology Matrix

variable {L α r ω B : ℝ} {m : ℕ} {f : Filter ℕ} {x : VecSeq} {g h : ℕ → ℤ}

theorem coeff_bound (hl : 0 < L) :
    ∀ᶠ a in atTop, |coeffT L a| ≤ 2 ∧ |coeffR L a| ≤ 2 ∧ |coeffH L a| ≤ 2 := by
  have h := physical_parameters hl
  filter_upwards [h.p.abs.eventually (gt_mem_nhds (by norm_num : |(1:ℝ)/2| < 2)),
    h.q.abs.eventually (gt_mem_nhds (by norm_num : |(5:ℝ)/4| < 2)),
    h.h.abs.eventually (gt_mem_nhds (by norm_num : |(5:ℝ)/16| < 2))]
    with a ht hr hh
  exact ⟨ht.le,hr.le,hh.le⟩

theorem corr_bound {x : Fin (dim m) → ℝ} (hx : ∑ i, x i ^ 2 ≤ B ^ 2)
    (h : |coeffT L m| ≤ 2 ∧ |coeffR L m| ≤ 2 ∧ |coeffH L m| ≤ 2) (i : Fin (dim m)) :
    |corr L x i| ≤ 16 * |B| := by
  have hb (k) : |x k| ≤ |B| := by
    rw [← read_idx x k]
    exact read_bound _ _ hx
  have h₁ (k j) : |wt m j * x k| ≤ 2 * |B| := by
    rw [abs_mul]
    exact mul_le_mul (wt_bound _ _) (hb _) (abs_nonneg _) (by norm_num)
  have h₂ (k j) : |wr m j * x k| ≤ 2 * |B| := by
    rw [abs_mul]
    exact mul_le_mul (wr_bound _ _) (hb _) (abs_nonneg _) (by norm_num)


  have hm {x y A C : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ C) : |x*y| ≤ A*C := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hs {x y A C : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ C) : |x+y| ≤ A+C :=
    (abs_add_le _ _).trans (add_le_add hx hy)
  have hH : |coeffH L m/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [h.2.2]
  rw [corr,sub_eq_add_neg]
  refine (hs (C:=1*(2*(2*|B|)+2*(2*|B|))) (hs (hm h.1 (h₁ _ _)) (hm h.2.1 (h₂ _ _))) ?_).trans ?_
  · rw [abs_neg]
    exact hm hH (hs (hm (wt_bound _ _) (h₂ _ _)) (hm (wr_bound _ _) (h₁ _ _)))
  · linarith

theorem near_roots (R G H Λ α : ℝ) (he : H = Λ-1/4-G) :
    min |R-G| |R-H| ≤
    min |(R+1/2)-(G+α)| |Λ-(G+α)-(R+1/2)| + (|α|+1) := by
  rw [← min_add_add_right]
  apply le_min
  · apply le_trans (min_le_left _ _)
    rw [abs_le]
    constructor <;> linarith [le_abs_self α,neg_le_abs α,
      le_abs_self ((R+1/2)-(G+α)),neg_le_abs ((R+1/2)-(G+α))]
  · apply le_trans (min_le_right _ _)
    rw [abs_le]
    constructor <;> linarith [le_abs_self α,neg_le_abs α,
      le_abs_self (Λ-(G+α)-(R+1/2)),neg_le_abs (Λ-(G+α)-(R+1/2))]


theorem read_off {x : Fin (dim m) → ℝ} {j : ℤ} (hj : j ∉ Set.range (@idx m)) :
    read x j = 0 := by
  unfold read shifted
  split
  · next h =>
      apply False.elim
      apply hj
      refine ⟨⟨((2*m:ℤ)+AppendixB.zig j).toNat,by omega⟩,?_⟩
      simp only [idx]
      rw [show (((2*m:ℤ)+AppendixB.zig j).toNat:ℤ)-2*m = AppendixB.zig j by omega,zig_inv]
  · rfl

theorem focus_estimate {x : Fin (dim m) → ℝ}
    (hg : good L m) {c : ℝ} (hc : 0<c)
    (hd : 2*scale L m*c ≤ |scale L m - 2*((g m:ℝ)+α)|)
    (h : |coeffT L m| ≤ 2 ∧ |coeffR L m| ≤ 2 ∧ |coeffH L m| ≤ 2)
    (hx : ∑ i, x i ^ 2 ≤ B ^ 2)
    (he : ∀ i, |residual (op L m) (level L g α ω m) x i| ≤ |B|) (j : ℤ) :
    min |(j:ℝ)-g m| |(j:ℝ)-partner L g m| * |read x j| ≤
      (17*|B|+|ω| * |B|)/c + (|α|+1)*|B| := by
  by_cases hj : j ∈ Set.range (@idx m)
  · obtain ⟨i,rfl⟩ := hj
    rw [read_idx]
    have hb : |x i| ≤ |B| := by rw [← read_idx x i]; exact read_bound _ _ hx
    refine (mul_le_mul_of_nonneg_right (near_roots _ _ _ _ α (partner_eq L g m))
      (abs_nonneg (x i))).trans ?_
    rw [add_mul]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
    have hl := scale_pos L m
    have H := profile_distance hl ((idx i:ℝ)+1/2) ((g m:ℝ)+α)

    let d := min |((idx i:ℝ)+1/2)-((g m:ℝ)+α)| |scale L m-((g m:ℝ)+α)-((idx i:ℝ)+1/2)|
    have hd' : c*d ≤ |profile (scale L m) ((idx i:ℝ)+1/2) -
        profile (scale L m) ((g m:ℝ)+α)| := by
      refine le_trans ?_ H
      rw [le_div_iff₀ (by positivity)]
      change c*d*(2*scale L m) ≤ _*d
      rw [show c*d*(2*scale L m)=2*scale L m*c*d by ring]
      exact mul_le_mul_of_nonneg_right hd (le_min (abs_nonneg _) (abs_nonneg _))
    have hf : (profile (scale L m) ((idx i:ℝ)+1/2) - profile (scale L m) ((g m:ℝ)+α)) * x i =
        residual (op L m) (level L g α ω m) x i - corr L x i + ω*x i := by
      change _ = ((op L m *ᵥ x) i - level L g α ω m * x i) - _ + _
      rw [op_formula hg,level]
      ring
    rw [le_div_iff₀ hc]
    change d * _ * c ≤ _
    rw [show d * |x i| * c = c*d*|x i| by ring]
    refine (mul_le_mul_of_nonneg_right hd' (abs_nonneg _)).trans ?_
    rw [← abs_mul,hf]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (abs_sub _ _).trans ((add_le_add (he i) (corr_bound hx h i)).trans (by linarith))
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  · rw [read_off hj,abs_zero,mul_zero]
    positivity

theorem Focus.tight (hg : Focus L g r) (hf : f ≤ atTop)
    (hb : ∀ᶠ a in f, ∑ i, x a i ^ 2 ≤ B ^ 2)
    (he : ∀ᶠ a in f, ∀ i, |residual (op L a) (level L g α ω a) (x a) i| ≤ |B|) :
    Tight f x g (partner L g) := by
  obtain ⟨c,hc,hd⟩ := hg.uniform α
  refine ⟨(17*|B|+|ω| * |B|)/c + (|α|+1)*|B|,?_⟩
  filter_upwards [hb,he,hd.filter_mono hf,(coeff_bound hg.pos).filter_mono hf,
    (good_eventually hg.pos).filter_mono hf] with a ha he' hd' hq hk
  exact focus_estimate hk hc hd' hq ha he'


theorem Tight.decay (ht : Tight f x g h) (hf : f ≤ atTop)
    {k : ℕ → ℤ} {s t : ℝ} (hg : Speed g r) (hh : Speed h s) (hk : Speed k t)
    (hr : t ≠ r) (hs : t ≠ s) :
    Tendsto (fun a => read (x a) (k a)) f (𝓝 0) := by
  obtain ⟨C,hc⟩ := ht
  let d a := min |(k a:ℝ)-g a| |(k a:ℝ)-h a|
  have hd : Tendsto d f atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [((hk.escapes hg hr).eventually (eventually_ge_atTop b)).filter_mono hf,
      ((hk.escapes hh hs).eventually (eventually_ge_atTop b)).filter_mono hf] with a h₁ h₂
    exact le_min h₁ h₂
  have hC := (tendsto_const_nhds (x := C)).div_atTop hd
  have h0 : Tendsto (fun a => |read (x a) (k a)|) f (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hC (.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [hc,hd.eventually (eventually_gt_atTop 0)] with a ha hb
    rw [le_div_iff₀ hb,mul_comm]
    exact ha _
  exact (show Tendsto (fun a => -|read (x a) (k a)|) f (𝓝 0) by simpa using h0.neg).squeeze
    h0 (fun _ => neg_abs_le _) (fun _ => le_abs_self _)

end SynchronousBinary.Tsirelson.Band

