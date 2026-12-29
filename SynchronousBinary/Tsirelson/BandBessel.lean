import SynchronousBinary.Tsirelson.BandLattice
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Construct the eigenfunction for the undisplaced ladder by convolving
the two absolutely convergent exponential series. Its coefficients sum to one. -/
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.Band.Lattice
open scoped RealInnerProductSpace lp

def series (t : ℝ) : ℤ → ℝ :=
  Function.extend (fun n : ℕ => (n:ℤ)) (fun n => t ^ n / n.factorial) 0

lemma series_sum (t : ℝ) : HasSum (series t) (Real.exp t) := by
  rw [series,Real.exp_eq_exp_ℝ,hasSum_extend_zero (by exact_mod_cast Int.ofNat_injective)]
  exact NormedSpace.expSeries_div_hasSum_exp _

lemma series_step (t : ℝ) (i : ℤ) : (i:ℝ) * series t i = t * series t (i-1) := by
  have pos (n : ℕ) : series t (n:ℤ) = t^n / n.factorial := by
    exact Int.ofNat_injective.extend_apply _ _ _
  have neg (k : ℤ) (hk : k < 0) : series t k = 0 := by
    apply Function.extend_apply'
    rintro ⟨n,hn⟩
    omega
  rcases lt_trichotomy i 0 with h|h|h
  · rw [neg _ h,neg _ (by omega),mul_zero,mul_zero]
  · subst i; rw [Int.cast_zero,zero_mul,neg _ (by omega),mul_zero]
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = ((n+1 : ℕ) : ℤ) := ⟨i.toNat - 1,by omega⟩
    rw [pos,show ((n+1:ℕ):ℤ)-1 = n by omega,pos,Nat.factorial_succ,pow_succ]
    push_cast
    field_simp

def term (t : ℝ) (i j : ℤ) := series t j * series (-t) (j-i)

def coeff (t : ℝ) (i : ℤ) := ∑' j, term t i j

def twist : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun z := (z.2,z.2-z.1)
  invFun z := (z.1-z.2,z.1)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

lemma term_sum (t : ℝ) : HasSum (fun z : ℤ × ℤ => term t z.1 z.2) 1 := by
  have h := (series_sum t).mul (series_sum (-t))
    ((series_sum t).summable.norm.mul_norm (series_sum (-t)).summable.norm).of_norm
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  exact twist.hasSum_iff.mpr h

lemma coeff_sum (t : ℝ) : HasSum (coeff t) 1 :=
  (term_sum t).prod_fiberwise fun i => ((term_sum t).summable.prod_factor i).hasSum


lemma coeff_square (t : ℝ) : Summable fun i => coeff t i ^ 2 := by
  have h := (coeff_sum t).summable.norm
  simpa only [sq,Function.comp_def] using (h.mul_norm h).of_norm.comp_injective
    (show Function.Injective (fun i : ℤ => (i,i)) from fun _ _ e => congrArg Prod.fst e)

lemma coeff_step (t : ℝ) (i : ℤ) :
    (i:ℝ) * coeff t i = t * (coeff t (i-1) + coeff t (i+1)) := by
  have hs (n : ℤ) : HasSum (term t n) (coeff t n) :=
    ((term_sum t).summable.prod_factor n).hasSum
  have hm := (Equiv.addRight (-1:ℤ)).hasSum_iff.mpr (hs (i-1))
  apply ((hs i).mul_left (i:ℝ)).unique
  apply ((hm.add (hs (i+1))).mul_left t).congr_fun
  intro j
  simp only [Function.comp_apply,Equiv.coe_addRight,← sub_eq_add_neg,term,
    show j-1-(i-1)=j-i by omega,show j-(i+1)=j-i-1 by omega]
  have h := series_step (-t) (j-i)
  push_cast at h
  linear_combination (series (-t) (j-i)) * series_step t j - series t j * h

theorem zero_mode (a c : ℝ) (ha : a ≠ 0) :
    ∃ x : Vec, ‖x‖ = 1 ∧ Eqn a 0 c x := by
  let t := -c / a
  let v : Vec := ⟨coeff t, (square_iff _).mpr (coeff_square t)⟩
  have hv : v ≠ 0 := by
    intro h
    have hz : HasSum (coeff t) 0 := hasSum_zero.congr_fun fun i =>
      congrArg (fun x : Vec => x i) h
    exact one_ne_zero ((coeff_sum t).unique hz)
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  intro i
  change (a * i + 0) * (‖v‖⁻¹ * coeff t i) + c *
    (‖v‖⁻¹ * coeff t (i-1) + ‖v‖⁻¹ * coeff t (i+1)) = 0
  have h := coeff_step t i
  have ht : t * a = -c := div_mul_cancel₀ _ ha
  linear_combination a * ‖v‖⁻¹ * h + ‖v‖⁻¹ * (coeff t (i-1) + coeff t (i+1)) * ht

theorem displaced_zero {a b c : ℝ} (ha : a ≠ 0) (hb : ∀ k : ℤ, a * k ≠ b)
    {v : ℤ → ℝ} (hv : Summable (fun i => v i ^ 2)) (he : Eqn a b c v) : ∀ i, v i = 0 := by
  obtain ⟨x,hx,h⟩ := zero_mode a c ha
  let y : Vec := ⟨v,(square_iff _).mpr hv⟩
  have h0 : y = 0 := h.spectrum ha hx (y := y) he hb
  exact fun i => congrArg (fun z : Vec => z i) h0

end SynchronousBinary.Tsirelson.Band.Lattice

