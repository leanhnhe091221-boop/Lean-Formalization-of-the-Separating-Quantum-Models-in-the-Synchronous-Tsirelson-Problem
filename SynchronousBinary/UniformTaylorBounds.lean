import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Explicit Taylor remainder bounds for Banach-valued curves. The deliberately
nonoptimal constants allow direct uniform estimates from derivative bounds. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.UniformTaylor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma norm_sub_le (f f' : ℝ → E) (t C : ℝ)
    (hf : ∀ s, HasDerivAt f (f' s) s)
    (hC : ∀ s, |s|≤|t| → ‖f' s‖≤C) : ‖f t-f 0‖≤C*|t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s:=Set.Icc (-|t|) |t|) (x:=0) (y:=t)
    (fun s _ => (hf s).hasDerivWithinAt)
    (fun s hs => hC s (abs_le.mpr hs)) (convex_Icc _ _)
    (show (0:ℝ)∈Set.Icc (-|t|) |t| from ⟨neg_nonpos.mpr (abs_nonneg t),abs_nonneg t⟩)
    (abs_le.mp (le_refl |t|))
  simpa only [sub_zero,Real.norm_eq_abs] using h

theorem first_order (f f' f'' : ℝ → E) (C : ℝ) (hC : 0≤C)
    (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : ∀ s, HasDerivAt f' (f'' s) s)
    (hbound : ∀ s, ‖f'' s‖≤C) (t : ℝ) :
    ‖f t-f 0-t • f' 0‖≤C*|t|^2 := by
  have hs (s : ℝ) : ‖f' s-f' 0‖≤C*|s| :=
    norm_sub_le f' f'' s C hf' (fun u _ => hbound u)
  have hd (s : ℝ) : HasDerivAt (fun u => f u-f 0-u • f' 0) (f' s-f' 0) s := by
    convert ((hf s).sub_const (f 0)).sub ((hasDerivAt_id s).smul_const (f' 0)) using 1 <;>
      first | rfl | simp
  have h := norm_sub_le (fun s => f s-f 0-s • f' 0) (fun s => f' s-f' 0)
    t (C*|t|) hd (fun s hst => (hs s).trans (mul_le_mul_of_nonneg_left hst hC))
  simpa only [sub_self,zero_smul,sub_zero,pow_two,mul_assoc] using h

theorem second_order (f f' f'' f''' : ℝ → E) (C : ℝ) (hC : 0≤C)
    (hf : ∀ s, HasDerivAt f (f' s) s)
    (hf' : ∀ s, HasDerivAt f' (f'' s) s)
    (hf'' : ∀ s, HasDerivAt f'' (f''' s) s)
    (hbound : ∀ s, ‖f''' s‖≤C) (t : ℝ) :
    ‖f t-f 0-t • f' 0-(t^2/2) • f'' 0‖≤C*|t|^3 := by
  have hs (s : ℝ) := first_order f' f'' f''' C hC hf' hf'' hbound s
  have hd (s : ℝ) : HasDerivAt
      (fun u => f u-f 0-u • f' 0-(u^2/2) • f'' 0)
      (f' s-f' 0-s • f'' 0) s := by
    have hq : HasDerivAt (fun u : ℝ => u^2/2) s s := by
      convert ((hasDerivAt_id s).pow 2).div_const 2 using 1 <;> first | rfl | norm_num
    convert
      (((hf s).sub_const (f 0)).sub ((hasDerivAt_id s).smul_const (f' 0))).sub
        (hq.smul_const (f'' 0)) using 1 <;> first | rfl | simp
  have h := norm_sub_le (fun s => f s-f 0-s • f' 0-(s^2/2) • f'' 0)
    (fun s => f' s-f' 0-s • f'' 0) t (C*|t|^2) hd
    (fun s hst => (hs s).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg s) hst 2) hC))
  simpa only [sub_self,zero_smul,zero_pow (by decide : 2≠0),zero_div,sub_zero,
    pow_succ,mul_assoc] using h

end SynchronousBinary.UniformTaylor
