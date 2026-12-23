import SynchronousBinary.Six.Geometry.SixWallLimits
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! Selection of integer distances on a single scale, with a prescribed
residue modulo eight and a prescribed limiting phase. Translation of a finite
circle net gives uniform control over the starting point of every window. -/
noncomputable section
namespace SynchronousBinary.Six.Walls
open Real Filter Set Metric Finset
open scoped Real Topology Classical

theorem clock_angle : ∃ θ : ℝ, 0<θ ∧ θ<π/8 ∧ Irrational (θ/π) := by
  obtain ⟨x,irr,x0,x1⟩ := exists_irrational_btwn (by norm_num : (0:ℝ)<1/8)
  refine ⟨x*π,mul_pos x0 Real.pi_pos,?_,by simpa only [mul_div_cancel_right₀ _ Real.pi_pos.ne'] using irr⟩
  linarith only [mul_lt_mul_of_pos_right x1 Real.pi_pos]

private lemma bounded_net {a : ℝ} (irr : Irrational a) {ε : ℝ} (e0 : 0<ε) :
    ∃ B : ℕ,∀ start target : Phase, ∃ k : ℕ,k≤2*B ∧ dist (start+k • (a:Phase)) target<ε := by
  have dense : DenseRange (fun i : ℤ=>i • (a:Phase)) := AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irr)
  obtain ⟨s,cover⟩ := isCompact_univ.elim_finite_subcover (fun i : ℤ=>ball (i • (a:Phase)) ε) (fun _=>isOpen_ball) (by
    intro x _; obtain ⟨i,hi⟩ := dense.exists_dist_lt x e0; exact mem_iUnion.mpr ⟨i,hi⟩)
  let B := s.sup Int.natAbs; refine ⟨B,?_⟩; intro start target
  let base := start+B • (a:Phase)
  obtain ⟨z,hz'⟩ := mem_iUnion.mp (cover (mem_univ (target-base)))
  obtain ⟨hz,hit⟩ := mem_iUnion.mp hz'; change dist (target-base) (z • (a:Phase))<ε at hit
  have ab : z.natAbs≤B := le_sup hz
  have az : |z|≤(B:ℤ) := by rw [←Int.natCast_natAbs]; exact_mod_cast ab
  have lo := (abs_le.mp az).1; have hi := (abs_le.mp az).2
  let k := ((B:ℤ)+z).toNat; have ek : (k:ℤ)=(B:ℤ)+z := Int.toNat_of_nonneg (by omega)
  refine ⟨k,by omega,?_⟩
  have shift : start+k • (a:Phase)=base+z • (a:Phase) := by rw [←natCast_zsmul (a:Phase) k,ek,add_zsmul,natCast_zsmul]; dsimp [base]; abel
  rw [shift,dist_comm,←dist_sub_right _ _ base]; simpa only [add_sub_cancel_left] using hit

private lemma one_window {θ : ℝ} (irr : Irrational (θ/π)) (n : ℕ) :
    ∃ B : ℕ,∀ (a : ℝ) (x : Phase) (r : ℕ), 0≤a → r<8 →
    let T : ℝ := 16*((B:ℝ)+1)*(n+1); ∃ p : ℕ,p%8=r ∧ |(p:ℝ)/T-a|≤2/(n+1:ℝ) ∧ dist (phase p θ) x<1/(n+1:ℝ) := by
  have irr8 : Irrational (8*(θ/π)) := irr.natCast_mul (m:=8) (by decide)
  obtain ⟨B,net⟩ := bounded_net irr8 (by positivity : 0<1/((n:ℝ)+1))
  refine ⟨B,?_⟩; intro a x r ha hr; dsimp only
  let T : ℝ := 16*((B:ℝ)+1)*(n+1); have t0 : 0<T := by dsimp [T]; positivity
  let j := ⌊a*T/8⌋₊; let start := 8*j+r
  obtain ⟨k,hk,hit⟩ := net (phase start θ) x
  refine ⟨start+8*k,by dsimp [start]; omega,?_,?_⟩
  · change |((start+8*k:ℕ):ℝ)/T-a|≤2/((n:ℝ)+1)
    have floor := Nat.floor_le (by positivity : 0≤a*T/8); have up := Nat.lt_floor_add_one (a*T/8)
    change (j:ℝ)≤a*T/8 at floor; change a*T/8<(j:ℝ)+1 at up
    have kr : (k:ℝ)≤2*(B:ℝ) := by exact_mod_cast hk
    have rr : (r:ℝ)<8 := by exact_mod_cast hr
    have mag : |((start+8*k:ℕ):ℝ)-a*T|≤32*((B:ℝ)+1) := by
      rw [abs_le]; dsimp [start]; push_cast; constructor <;> linarith only [floor,up,kr,rr,Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) B]
    rw [show ((start+8*k:ℕ):ℝ)/T-a=(((start+8*k:ℕ):ℝ)-a*T)/T by rw [sub_div,mul_div_cancel_right₀ _ t0.ne'],abs_div,abs_of_pos t0,div_le_iff₀ t0]
    calc _ ≤ 32*((B:ℝ)+1) := mag
         _ = _ := by dsimp [T]; field_simp; ring
  · rw [phase_add]; have e : phase (8*k) θ=k • ((8*(θ/π):ℝ):Phase) := by
      dsimp [phase,cut]; rw [←AddCircle.coe_nsmul,nsmul_eq_mul]; congr 1; push_cast; ring
    rwa [e]

/-- One diverging scale serves *all* distances and phases, including the six
classes of central and auxiliary residues needed by the construction. -/
theorem position_scale {θ : ℝ} (irr : Irrational (θ/π)) :
    ∃ T : ℕ→ℝ,(∀ n,0<T n) ∧ Tendsto T atTop atTop ∧
      ∀ (a : ℝ) (x : Phase) (r : ℕ),0≤a → r<8 →
      ∃ p : ℕ→ℕ,(∀ n,p n%8=r) ∧ Tendsto (fun n=>(p n:ℝ)/T n) atTop (𝓝 a) ∧ Tendsto (fun n=>phase (p n) θ) atTop (𝓝 x) := by
  choose B win using one_window irr
  let T := fun n : ℕ=>16*((B n:ℝ)+1)*(n+1)
  refine ⟨T,fun _=>by dsimp [T]; positivity,tendsto_atTop_mono (f:=fun n : ℕ=>(n:ℝ)) ?_ tendsto_natCast_atTop_atTop,?_⟩
  · intro n; dsimp [T]; nlinarith only [Nat.cast_nonneg (α:=ℝ) (B n),Nat.cast_nonneg (α:=ℝ) n,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (B n)) (Nat.cast_nonneg (α:=ℝ) n)]
  · intro a x r ha hr; choose p res len ph using (fun n=>win n a x r ha hr)
    refine ⟨p,res,Metric.tendsto_nhds.mpr ?_,Metric.tendsto_nhds.mpr ?_⟩
    · intro ε e0; have e := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2
      filter_upwards [e.eventually_lt_const (by simpa using e0)] with n hn
      rw [Real.dist_eq]; exact (len n).trans_lt (by simpa only [mul_one_div] using hn)
    · intro ε e0; filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually_lt_const e0] with n hn; exact (ph n).trans hn

end SynchronousBinary.Six.Walls
