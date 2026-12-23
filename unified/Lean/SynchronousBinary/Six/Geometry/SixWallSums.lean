import SynchronousBinary.Six.Analysis.SixScalarWalls

/-! Counting the positive Dirichlet eigenvalues, including a possible zero
at the cutoff. The finite sine-sum identity is exact, not asymptotic. -/
noncomputable section
namespace SynchronousBinary.Six.Walls
open Real Finset
open scoped Real Classical

def halfStep (n : ℕ) : ℝ := π/(2*n)
def cut (n : ℕ) (θ : ℝ) : ℝ := n*θ/π

private lemma cos_sum (w : ℝ) (h : ℕ) :
    (∑ k∈range h,2*cos (2*((k:ℝ)+1)*w))*sin w=sin ((2*(h:ℝ)+1)*w)-sin w := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,add_mul,ih,Nat.cast_succ]
    have e := Real.sin_sub_sin ((2*((h:ℝ)+1)+1)*w) ((2*(h:ℝ)+1)*w)
    rw [show ((2*((h:ℝ)+1)+1)*w-(2*(h:ℝ)+1)*w)/2=w by ring,
        show ((2*((h:ℝ)+1)+1)*w+(2*(h:ℝ)+1)*w)/2=2*((h:ℝ)+1)*w by ring] at e
    linarith only [e]

lemma halfStep_range {n : ℕ} (hn : 0<n) : 0<halfStep n ∧ halfStep n<π := by
  have h : (1:ℝ)≤n := by exact_mod_cast hn
  constructor; · dsimp [halfStep]; positivity
  · rw [halfStep,div_lt_iff₀ (by positivity)]; nlinarith only [Real.pi_pos,mul_le_mul_of_nonneg_left h Real.pi_pos.le]

lemma wall_cut {n : ℕ} (hn : 0<n) {θ : ℝ} (t0 : 0≤θ) (tπ : θ<π) :
    wall n θ=∑ k∈range ⌊cut n θ⌋₊,2*(cos (2*((k:ℝ)+1)*halfStep n)-cos θ) := by
  let x := cut n θ; let w := halfStep n
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have cut0 : 0≤x := by dsimp [x,cut]; positivity
  have small : ⌊x⌋₊ < n := (Nat.floor_lt cut0).mpr (by dsimp [x,cut]; rw [div_lt_iff₀ Real.pi_pos]; gcongr)
  have num : ((n-1:ℕ):ℝ)+1=n := by rw [Nat.cast_sub (by omega)]; norm_num
  have a (i : Fin (n-1)) : angle i=2*((i.val:ℝ)+1)*w := by rw [angle,num]; dsimp [w,halfStep]; field_simp
  let f := fun k : ℕ=>2*(cos (2*((k:ℝ)+1)*w)-cos θ)
  have raw : wall n θ=∑ k∈range (n-1),(f k)⁺ := by
    unfold wall; simp only [eigen,a]; exact Fin.sum_univ_eq_sum_range (fun k=>(f k)⁺) (n-1)
  rw [raw]; symm
  apply sum_subset_zero_on_sdiff (range_mono (show ⌊x⌋₊≤n-1 by omega))
  · intro k hk; obtain ⟨inRange,notShort⟩ := mem_sdiff.mp hk
    have k0 := mem_range.mp inRange; have k1 : ⌊x⌋₊≤k := Nat.le_of_not_gt (fun h=>notShort (mem_range.mpr h))
    have angled := angle_range (⟨k,k0⟩ : Fin (n-1)); rw [a] at angled
    have above : θ≤2*((k:ℝ)+1)*w := by
      have kk : x<(k:ℝ)+1 := (Nat.lt_floor_add_one x).trans_le (add_le_add_left (Nat.cast_le.mpr k1) 1)
      change (n:ℝ)*θ/π<(k:ℝ)+1 at kk; rw [div_lt_iff₀ Real.pi_pos] at kk
      dsimp [w,halfStep]; field_simp; linarith only [kk]
    apply posPart_eq_zero.mpr; dsimp [f]; have e := Real.cos_le_cos_of_nonneg_of_le_pi t0 angled.2.le above; linarith
  · intro k hk; have k1 := mem_range.mp hk; have k0 := (Nat.le_floor_iff cut0).mp (show k+1≤⌊x⌋₊ by omega)
    change ((k+1:ℕ):ℝ)≤(n:ℝ)*θ/π at k0; rw [le_div_iff₀ Real.pi_pos,Nat.cast_succ] at k0
    apply Eq.symm; apply posPart_eq_self.mpr; dsimp [f]; have below : 2*((k:ℝ)+1)*w≤θ := by dsimp [w,halfStep]; field_simp; linarith only [k0]
    have ph := (halfStep_range hn).1; have e := Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp only [w]; positivity) tπ.le below; linarith

/-- Formula valid even if the last sampled phase equals the cutoff. -/
theorem wall_exact {n : ℕ} (hn : 0<n) {θ : ℝ} (t0 : 0≤θ) (tπ : θ<π) :
    wall n θ=sin (θ+(1-2*Int.fract (cut n θ))*halfStep n)/sin (halfStep n)-1-2*⌊cut n θ⌋₊*cos θ := by
  let w := halfStep n; let x := cut n θ; let h := ⌊x⌋₊
  have wp := halfStep_range hn; have sp : 0<sin w := Real.sin_pos_of_pos_of_lt_pi wp.1 wp.2
  have x0 : 0≤x := by dsimp [x,cut]; positivity
  have fx : Int.fract x=x-(h:ℝ) := by rw [Int.fract,←Int.natCast_floor_eq_floor x0,Int.cast_natCast]
  have nw : 2*x*w=θ := by dsimp [x,w,cut,halfStep]; field_simp
  have ang : θ+(1-2*Int.fract x)*w=(2*(h:ℝ)+1)*w := by rw [fx]; linarith only [nw]
  change wall n θ=sin (θ+(1-2*Int.fract x)*w)/sin w-1-2*(h:ℝ)*cos θ
  rw [ang,wall_cut hn t0 tπ]; simp only [mul_sub,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  have e := (eq_div_iff sp.ne').mpr (cos_sum w h)
  change (∑ k∈range h,2*cos (2*((k:ℝ)+1)*w)) - h*(2*cos θ)=_
  rw [e,sub_div,div_self sp.ne']; ring

end SynchronousBinary.Six.Walls
