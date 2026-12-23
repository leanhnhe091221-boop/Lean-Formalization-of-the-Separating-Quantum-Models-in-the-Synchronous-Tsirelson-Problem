import SynchronousBinary.Six.Geometry.SixAtlasShortPieces

/-! The level errors used on the auxiliary and growing central windows tend
to zero on the concrete integer scale. In particular multiplication by the
number of central sites is allowed *before* taking the small-bias limit. -/
noncomputable section
namespace SynchronousBinary.Six.Word
open Real Filter
open scoped Topology

theorem chart_rates {m N : ℕ→ℕ} (W : ∀ n,AlgebraicWord (m n) (N n)) (hm : ∀ n,2≤m n) (top : Tendsto m atTop atTop) (d : ℕ→ℝ)
    (d0 : ∀ n,0≤d n) (small : ∀ n,d n≤1/(m n:ℝ)) :
    Tendsto (fun n=>Atlas.levelError (m n) (2*m n) (W n).α) atTop (𝓝 0) ∧
    Tendsto (fun n=>(m n:ℝ)^2*((W n).α-1)) atTop (𝓝 0) ∧ Tendsto (fun n=>(m n:ℝ)*d n^2) atTop (𝓝 0) := by
  let x := fun n=>(m n:ℝ); let η := fun n=>(W n).α-1
  have xt : Tendsto x atTop atTop := tendsto_natCast_atTop_atTop.comp top
  have two (n) : (2:ℝ)≤x n := by change (2:ℝ)≤(m n:ℝ); exact_mod_cast hm n
  have one (n) : 1≤x n := by linarith only [two n]
  have xp (n) : 0<x n := zero_lt_one.trans_le (one n)
  have ep (n) : 0≤η n := sub_nonneg.mpr (W n).gt_one.le
  have e2 (n) : x n^2*η n≤1/x n := by
    rw [le_div_iff₀ (xp n)]; have e := ((W n).step_rate (hm n)).1.le
    have cmp := pow_le_pow_right₀ (one n) (by decide : 3≤112); change x n^112*η n≤1 at e
    exact (by calc x n^2*η n*x n = x n^3*η n := by ring
                   _ ≤ x n^112*η n := mul_le_mul_of_nonneg_right cmp (ep n)
                   _ ≤ _ := e)
  have bound (n) : Atlas.levelError (m n) (2*m n) (W n).α≤801/x n := by
    dsimp only [Atlas.levelError]; push_cast; change 9/x n^2+(32*(2*x n)+8)*11*η n≤801/x n
    have sq : x n≤x n^2 := by simpa only [←sq,pow_one,mul_one] using mul_le_mul_of_nonneg_left (one n) (xp n).le
    have d9 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤9) (xp n) sq
    have t := mul_le_mul_of_nonneg_right sq (ep n); have q := mul_le_mul_of_nonneg_right (one n) (ep n)
    have s := e2 n; simp only [div_eq_mul_inv] at d9 s ⊢; linarith only [d9,t,q,s]
  have dx (n) : x n*d n^2≤1/x n := by
    have p := pow_le_pow_left₀ (d0 n) (small n) 2
    calc _ ≤ x n*(1/x n)^2 := mul_le_mul_of_nonneg_left p (xp n).le
         _ = _ := by field_simp
  exact ⟨squeeze_zero' (Eventually.of_forall (fun n=>by dsimp [Atlas.levelError]; have := ep n; push_cast; change 0≤9/x n^2+(32*(2*x n)+8)*11*η n; positivity [xp n])) (Eventually.of_forall bound) (xt.const_div_atTop 801),squeeze_zero' (Eventually.of_forall (fun n=>mul_nonneg (sq_nonneg _) (ep n))) (Eventually.of_forall e2) (xt.const_div_atTop 1),squeeze_zero' (Eventually.of_forall (fun n=>mul_nonneg (xp n).le (sq_nonneg _))) (Eventually.of_forall dx) (xt.const_div_atTop 1)⟩

end SynchronousBinary.Six.Word
