import SynchronousBinary.Tsirelson.DistancesSkewWindow
import SynchronousBinary.Tsirelson.BandSelector

/-! Selection of separated centers of prescribed parity and density for
the additional and final groups of Lemma 15.1. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.Distances
open Filter Topology Matrix
set_option maxHeartbeats 1000000

def stride (a : ℕ) := ⌊Real.sqrt (dim a:ℝ)⌋₊

theorem stride_top : Tendsto stride atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp dim_top)

theorem stride_density : Tendsto (fun a => (stride a:ℝ) / (dim a:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (Real.tendsto_sqrt_atTop.comp dim_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun a => by positivity)
    fun a => ?_
  have hd : (0:ℝ) < dim a := by unfold dim; positivity
  change _ ≤ 1 / Real.sqrt (dim a:ℝ)
  rw [div_le_div_iff₀ hd (Real.sqrt_pos.mpr hd), one_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans
    (Real.mul_self_sqrt hd.le).le

def location (t : ℝ) (p j a : ℕ) :=
  2 * (⌊(t/2) * (dim a:ℝ)⌋₊ + j * stride a) + p

theorem location_parity (t : ℝ) {p : ℕ} (hp : p ≤ 1) (j a : ℕ) :
    location t p j a % 2 = p := by unfold location; omega

theorem location_density {t : ℝ} (ht : 0 < t) (p j : ℕ) :
    Tendsto (fun a => (location t p j a:ℝ)/(dim a:ℝ)) atTop (𝓝 t) := by
  have h := (tendsto_nat_floor_mul_div_atTop (show 0 ≤ t/2 by positivity)).comp dim_top
  have hh := ((h.add (stride_density.const_mul (j:ℝ))).const_mul 2).add
    ((tendsto_const_nhds (x:=(p:ℝ))).div_atTop dim_top)
  rw [mul_zero,add_zero,add_zero,show 2*(t/2)=t by ring] at hh
  apply hh.congr'
  filter_upwards with a
  simp only [location, Function.comp_apply]
  push_cast
  ring

def Before (k m : ℕ → ℕ) := ∀ D : ℕ, ∀ᶠ a in atTop, k a + D ≤ m a

theorem location_before (t : ℝ) (p : ℕ) {i j : ℕ} (h : i < j) :
    Before (location t p i) (location t p j) := by
  intro D
  filter_upwards [stride_top.eventually (eventually_ge_atTop D)] with a ha
  have he := Nat.mul_le_mul_right (stride a) (show i+1 ≤ j from h)
  rw [Nat.add_mul,one_mul] at he
  unfold location
  omega

theorem density_before {k m : ℕ → ℕ} {t r : ℝ} (h : t < r)
    (hk : Tendsto (fun a => (k a:ℝ)/(dim a:ℝ)) atTop (𝓝 t))
    (hm : Tendsto (fun a => (m a:ℝ)/(dim a:ℝ)) atTop (𝓝 r)) : Before k m := by
  intro D
  have h' := hk.add ((tendsto_const_nhds (x := (D:ℝ))).div_atTop dim_top)
  rw [add_zero] at h'
  filter_upwards [h'.eventually_lt hm h] with a ha
  have hd : (0:ℝ) < dim a := by unfold dim; positivity
  rw [← add_div,div_lt_div_iff_of_pos_right hd] at ha
  exact_mod_cast ha.le

variable {v : Bases} {i j : LabelSeq} {x y : VecSeq} {k m : ℕ → ℕ} {u w : ℤ → ℝ}

theorem label_distinct (hi : Chosen v i x) (hj : Chosen v j y)
    (hx : Localized x k u) (hy : Localized y m w) (h : Before k m) :
    ∀ᶠ a in atTop, i a ≠ j a := by
  have hu : ∃ r, u r ≠ 0 := by
    by_contra! he
    have hh := hx.norm
    simp [he] at hh
    exact one_ne_zero (hh.unique hasSum_zero)
  obtain ⟨r,hr⟩ := hu
  have ha : Apart k m := fun D => (h D).mono fun _ h' => Or.inl h'
  have hne := (hy.escape ha r).eventually_lt ((hx.lim r).pow 2) (sq_pos_of_ne_zero hr)
  filter_upwards [hne] with a he
  intro hij
  have hh := hi a
  rw [hij,← hj a] at hh
  have heq (l : Fin (dim a)) : x a l ^ 2 = y a l ^ 2 := by
    rw [sq,sq]
    exact congrArg (fun M => M l l) hh
  apply he.ne
  unfold shifted
  split
  · exact (heq _).symm
  · rfl

end SynchronousBinary.Tsirelson.Band.Distances
