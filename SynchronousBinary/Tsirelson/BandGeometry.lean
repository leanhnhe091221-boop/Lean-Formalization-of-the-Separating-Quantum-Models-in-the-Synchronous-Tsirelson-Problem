import SynchronousBinary.Tsirelson.BandTight
import SynchronousBinary.Tsirelson.BandModel

/-! Geometry of the two roots. The integer g is the index ξ-1/2 of the
moving reference site up to the fixed offset α. -/
noncomputable section
set_option maxHeartbeats 950000
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology

def Speed (g : ℕ → ℤ) (r : ℝ) :=
  Tendsto (fun a => (g a:ℝ) / (dim a : ℝ)) atTop (𝓝 r)

def partner (L : ℝ) (g : ℕ → ℤ) (a : ℕ) : ℤ := (⌊(dim a:ℝ)/L⌋₊:ℤ)-g a

def level (L : ℝ) (g : ℕ → ℤ) (α ω : ℝ) (a : ℕ) :=
  profile (scale L a) ((g a:ℝ)+α) + ω

structure Focus (L : ℝ) (g : ℕ → ℤ) (r : ℝ) : Prop where
  pos : 0 < L
  speed : Speed g r
  bulk : |r| < 1/2
  sep : r ≠ 1/L-r
  center : r = 0 → ∀ a, g a = 0

variable {L α ω r s : ℝ} {g h : ℕ → ℤ} {f : Filter ℕ}

theorem Speed.translated (hg : Speed g r) (i : ℤ) : Speed (fun a => g a+i) r := by
  have h := (tendsto_const_nhds (x := (i:ℝ))).div_atTop dim_top
  unfold Speed at hg
  simpa only [Speed,Int.cast_add,add_div,add_zero] using
    hg.add h

theorem Speed.neg (hg : Speed g r) : Speed (fun a => -g a) (-r) := by
  unfold Speed at *
  simpa only [Int.cast_neg,neg_div] using hg.neg

theorem Speed.move (hg : Speed g r) (c : ℝ) :
    Tendsto (fun a => ((g a:ℝ)+c)/(dim a:ℝ)) atTop (𝓝 r) := by
  unfold Speed at hg
  simpa only [add_div,add_zero] using hg.add ((tendsto_const_nhds (x := c)).div_atTop dim_top)

theorem Speed.other (hg : Speed g r) (hl : 0 < L) :
    Speed (partner L g) (1/L-r) := by
  have h := (tendsto_nat_floor_mul_div_atTop (show (0:ℝ) ≤ 1/L by positivity)).comp dim_top
  unfold Speed at *
  simpa only [partner,Int.cast_sub,Int.cast_natCast,sub_div,Function.comp_def,
    div_mul_eq_mul_div,one_mul] using h.sub hg


theorem Speed.escapes (hg : Speed g r) (hh : Speed h s) (hrs : r ≠ s) :
    Tendsto (fun a => |(g a:ℝ)-(h a:ℝ)|) atTop atTop := by
  unfold Speed at *
  have h' := dim_top.atTop_mul_pos (abs_pos.mpr (sub_ne_zero.mpr hrs)) (hg.sub hh).abs
  apply h'.congr'
  filter_upwards with a
  have hd : 0 < (dim a:ℝ) := by unfold dim; positivity
  rw [← sub_div,abs_div,abs_of_pos hd,mul_div_cancel₀ _ hd.ne']

theorem Speed.interior (hg : Speed g r) (hr : |r| < 1/2) :
    ∀ᶠ a in atTop, |g a|+2 ≤ (2*a:ℤ) := by
  unfold Speed at hg
  have h := hg.abs.add ((tendsto_const_nhds (x := (3:ℝ))).div_atTop dim_top)
  rw [add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hr)] with a ha
  have hd : 0 < (dim a:ℝ) := by unfold dim; positivity
  rw [abs_div,abs_of_pos hd,← add_div,div_lt_iff₀ hd,← Int.cast_abs] at ha
  unfold dim at ha
  push_cast at ha
  have he : (|g a|:ℝ)+2 ≤ 2*a := by linarith
  exact_mod_cast he

theorem partner_partner (L : ℝ) (g : ℕ → ℤ) : partner L (partner L g) = g := by
  funext a
  simp only [partner,sub_sub_cancel]

theorem partner_eq (L : ℝ) (g : ℕ → ℤ) (a : ℕ) :
    (partner L g a : ℝ) = scale L a - 1/4 - g a := by
  simp [partner,scale]

theorem level_partner (L : ℝ) (g : ℕ → ℤ) (α ω : ℝ) :
    level L (partner L g) (1/4-α) ω = level L g α ω := by
  funext a
  rw [level,level,partner_eq]
  have h := scale_pos L a
  unfold profile
  field_simp
  ring


theorem Speed.ratio (hg : Speed g r) (hl : 0<L) (c : ℝ) :
    Tendsto (fun a => ((g a:ℝ)+c)/scale L a) atTop (𝓝 (r*L)) := by
  have h := (hg.move c).div (scale_ratio hl) (by positivity)
  rw [div_div_eq_mul_div,div_one] at h
  apply h.congr'
  filter_upwards with a
  have hd : (dim a:ℝ) ≠ 0 := by unfold dim; positivity
  exact div_div_div_cancel_right₀ hd _ _

theorem Speed.weights (hg : Speed g r) :
    Tendsto (fun a => wt a (g a)) atTop (𝓝 (amplitude r)) ∧
    Tendsto (fun a => wr a (g a)) atTop (𝓝 (amplitude r)) := by
  have hb : Tendsto (fun a => bPhys (2*a)*((g a:ℝ)+1/2)) atTop (𝓝 (4*r)) := by
    apply ((hg.move (1/2)).const_mul 4).congr'
    filter_upwards with a
    change _ = 4 / (dim a:ℝ) * _
    ring
  have hc : Tendsto (fun a => bPhys (2*a)*(1/2-(g a:ℝ))) atTop (𝓝 (4*(-r))) := by
    apply ((hg.neg.move (1/2)).const_mul 4).congr'
    filter_upwards with a
    change _ = 4 / (dim a:ℝ) * _
    rw [Int.cast_neg]
    ring
  constructor
  · exact ((hb.pow 2).const_sub 4).sqrt
  · simpa only [wr,amplitude,mul_neg,neg_sq] using ((hc.pow 2).const_sub 4).sqrt

theorem Speed.diagonal (hg : Speed g r) (hl : 0<L) (α ω : ℝ) (i : ℤ) :
    Tendsto (fun a => profile (scale L a) (((g a + i:ℤ):ℝ)+1/2) - level L g α ω a)
      atTop (𝓝 ((1-2*r*L)*((i:ℝ)+1/2-α) - ω)) := by
  let u := (i:ℝ)+1/2-α
  have h := ((((hg.ratio hl α).const_mul 2).const_sub 1).mul_const u).sub
    ((scale_inv hl).const_mul (u^2))
  rw [mul_zero,sub_zero,← mul_assoc] at h
  apply (h.sub_const ω).congr'
  filter_upwards with a
  rw [Int.cast_add,level,← sub_sub,show (g a:ℝ)+(i:ℝ)+1/2 =
    ((g a:ℝ)+α) + u by unfold u; ring,profile_translate (scale_pos L a)]
  ring


theorem Focus.other {L r : ℝ} (hg : Focus L g r)
    (hr : |1/L-r| < 1/2) (hs : 1/L-r ≠ 0) :
    Focus L (partner L g) (1/L-r) where
  pos := hg.pos
  speed := hg.speed.other hg.pos
  bulk := hr
  sep := by rw [sub_sub_cancel]; exact hg.sep.symm
  center := fun he => (hs he).elim

theorem Focus.uniform {L r : ℝ} (hg : Focus L g r) (α : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in atTop, 2*scale L a*c ≤
      |scale L a - 2*((g a:ℝ)+α)| := by
  have hp : 0 < |1-2*(r*L)| := by
    apply abs_pos.mpr
    intro h
    apply hg.sep
    have hl := hg.pos
    field_simp
    linarith
  let c := |1-2*(r*L)| / 4
  refine ⟨c,by unfold c; positivity,?_⟩
  have h := (((hg.speed.ratio hg.pos α).const_mul 2).const_sub 1).abs
  filter_upwards [h.eventually (lt_mem_nhds (show 2*c < |1-2*(r*L)| by unfold c; linarith))]
    with a ha
  have hs := scale_pos L a
  rw [show 1 - 2 * (((g a:ℝ)+α) / scale L a) =
    (scale L a - 2*((g a:ℝ)+α)) / scale L a by field_simp,abs_div,abs_of_pos hs,
    lt_div_iff₀ hs] at ha
  linarith

end SynchronousBinary.Tsirelson.Band

