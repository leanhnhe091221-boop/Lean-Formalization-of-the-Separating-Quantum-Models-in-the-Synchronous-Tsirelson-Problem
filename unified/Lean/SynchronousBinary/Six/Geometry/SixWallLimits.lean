import SynchronousBinary.Six.Geometry.SixWallExpansion

/-! Single and double wall asymptotics, with convergence of phases on the
circle (not of a discontinuous choice of fractional representatives). -/
noncomputable section
namespace SynchronousBinary.Six.Walls
open Real Filter Set
open scoped Real Topology

abbrev Phase := AddCircle (1:ℝ)
def periodicB : Phase → ℝ := AddCircle.liftIco (1:ℝ) 0 bernoulli₂
lemma periodicB_coe (x : ℝ) : periodicB x=bernoulli₂ (Int.fract x) := by
  rw [←AddCircle.coe_fract x]; exact AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg x,Int.fract_lt_one x⟩
lemma continuous_periodicB : Continuous periodicB :=
  AddCircle.liftIco_zero_continuous (by norm_num [bernoulli₂]) (by unfold bernoulli₂; fun_prop)
lemma periodicB_bound (x : ℝ) : |periodicB x|≤2 := by
  rw [periodicB_coe,bernoulli₂,abs_le]; have lo := Int.fract_nonneg x; have hi := (Int.fract_lt_one x).le
  constructor <;> linarith only [lo,hi,sq_nonneg (Int.fract x),pow_le_one₀ (n:=2) lo hi]

def phase (n : ℕ) (θ : ℝ) : Phase := ↑(cut n θ)
lemma phase_add (p q : ℕ) (θ : ℝ) : phase (p+q) θ=phase p θ+phase q θ := by simp [phase,cut,Nat.cast_add,add_mul,add_div]

def excess (n : ℕ) (θ : ℝ) := wall n θ-(bulk θ*n-(1-cos θ))

theorem leading_error {θ : ℝ} (t0 : 0≤θ) (tπ : θ<π) :
    Tendsto (fun n : ℕ=>(n:ℝ)*excess n θ+π*sin θ*periodicB (phase n θ)) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (3*π^2))
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have e := mul_le_mul_of_nonneg_left (wall_expansion hn t0 tπ) np.le
  change |(n:ℝ)*excess n θ+π*sin θ*periodicB (phase n θ)|≤3*π^2/n; rw [phase,periodicB_coe,excess]
  let r := wall n θ-(bulk θ*n-(1-cos θ)-π*sin θ/(n:ℝ)*bernoulli₂ (Int.fract (cut n θ)))
  calc _ = |(n:ℝ)*r| := by congr 1; dsimp [r]; field_simp; ring
       _ = (n:ℝ)*|r| := by rw [abs_mul,abs_of_pos np]
       _ ≤ (n:ℝ)*(12*halfStep n^2) := e
       _ = _ := by dsimp [halfStep]; field_simp; ring

theorem excess_zero {θ : ℝ} (t0 : 0≤θ) (tπ : θ<π) : Tendsto (fun n : ℕ=>excess n θ) atTop (𝓝 0) := by
  have hi := (leading_error t0 tπ).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have osc : Tendsto (fun n : ℕ=>π*sin θ*periodicB (phase n θ)/(n:ℝ)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (|π*sin θ| * 2))
    filter_upwards with n; rw [abs_div,abs_mul,abs_of_nonneg (show 0≤(n:ℝ) from Nat.cast_nonneg n)]
    gcongr; exact periodicB_bound _
  have h := hi.sub osc; rw [sub_zero] at h; apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have np : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp; ring

/-- Splitting a long interval at a single site costs `1-cos θ`, independently
of the chosen branch when both exterior walls are receding. -/
theorem single_deletion {θ : ℝ} (t0 : 0≤θ) (tπ : θ<π) {ι : Type*} {l : Filter ι} (p q : ι→ℕ)
    (hp : Tendsto p l atTop) (hq : Tendsto q l atTop) :
    Tendsto (fun k=>wall (p k) θ+wall (q k) θ-wall (p k+q k) θ) l (𝓝 (-(1-cos θ))) := by
  have e := excess_zero t0 tπ; have h := (((e.comp hp).add (e.comp hq)).sub (e.comp (hp.atTop_add_atTop hq))).sub (tendsto_const_nhds (x:=1-cos θ))
  convert h using 1
  · funext k; dsimp [excess]; push_cast; ring
  · simp

private lemma scaled_excess {θ : ℝ} (t0 : 0≤θ) (tπ : θ<π) {ι : Type*} {l : Filter ι} (T : ι→ℝ) (p : ι→ℕ)
    (hp : Tendsto p l atTop) {δ : ℝ} (δ0 : 0<δ) (scale : Tendsto (fun k=>(p k:ℝ)/T k) l (𝓝 δ))
    {x : Phase} (hx : Tendsto (fun k=>phase (p k) θ) l (𝓝 x)) :
    Tendsto (fun k=>T k*excess (p k) θ) l (𝓝 (-(π*sin θ/δ)*periodicB x)) := by
  have zero := (leading_error t0 tπ).comp hp
  have bounded := (continuous_periodicB.continuousAt.tendsto.comp hx).const_mul (π*sin θ)
  have h := (scale.inv₀ δ0.ne').mul (zero.sub bounded)
  apply (show δ⁻¹*(0-π*sin θ*periodicB x)= -(π*sin θ/δ)*periodicB x by ring) ▸ h.congr'
  filter_upwards [hp.eventually_gt_atTop 0] with k hk; dsimp [Function.comp_def]; rw [add_sub_cancel_right,inv_div]; have np : (p k:ℝ)≠0 := Nat.cast_ne_zero.mpr hk.ne'; field_simp

/-- The exact marginal coefficient of an auxiliary interval. Both endpoint
limits are taken on the torus, including phase zero. -/
theorem marginal_limit {θ : ℝ} (t0 : 0≤θ) (tπ : θ<π) {ι : Type*} {l : Filter ι} (T : ι→ℝ) (p q : ι→ℕ)
    (hp : Tendsto p l atTop) (hq : Tendsto q l atTop) {δ : ℝ} (δ0 : 0<δ)
    (ps : Tendsto (fun k=>(p k:ℝ)/T k) l (𝓝 δ)) (qs : Tendsto (fun k=>(q k:ℝ)/T k) l (𝓝 δ))
    {x y : Phase} (xp : Tendsto (fun k=>phase (p k) θ) l (𝓝 x)) (yq : Tendsto (fun k=>phase (q k) θ) l (𝓝 y)) :
    Tendsto (fun k=>π*T k*(wall (p k+q k) θ-wall (p k) θ-wall (q k) θ-(1-cos θ))) l
      (𝓝 (π^2*sin θ/δ*(periodicB x+periodicB y-periodicB (x+y)/2))) := by
  have both := scaled_excess t0 tπ T (fun k=>p k+q k) (hp.atTop_add_atTop hq) (add_pos δ0 δ0)
    (by simpa only [Nat.cast_add,add_div] using ps.add qs) (by simpa only [phase_add] using xp.add yq)
  have h := ((both.sub (scaled_excess t0 tπ T p hp δ0 ps xp)).sub (scaled_excess t0 tπ T q hq δ0 qs yq)).const_mul π
  convert h using 1
  · funext k; dsimp [excess]; push_cast; ring
  · congr 1; field_simp; ring

/-- Along the diagonal, the coefficient bracket is exactly `1/4-t` on
`[0,1/2]`; no density assertion about the fractional-part representatives is needed. -/
theorem diagonal_bracket {t : ℝ} (h0 : 0≤t) (h1 : t≤1/2) :
    periodicB (t:Phase)+periodicB (t:Phase)-periodicB ((t:Phase)+(t:Phase))/2=1/4-t := by
  rw [←AddCircle.coe_add,periodicB_coe,periodicB_coe (t+t),Int.fract_eq_self.mpr ⟨h0,by linarith⟩]
  rcases lt_or_eq_of_le (show t+t≤1 by linarith) with ht|ht
  · rw [Int.fract_eq_self.mpr ⟨add_nonneg h0 h0,ht⟩]; unfold bernoulli₂; ring
  · rw [ht,Int.fract_one]; have et : t=1/2 := by linarith
    rw [et]; norm_num [bernoulli₂]

end SynchronousBinary.Six.Walls
