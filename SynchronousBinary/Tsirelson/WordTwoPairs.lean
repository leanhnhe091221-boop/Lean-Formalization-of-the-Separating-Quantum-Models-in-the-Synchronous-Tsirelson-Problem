import SynchronousBinary.Tsirelson.WordGrid
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Simultaneous approximation with a uniform mesh over the integer lines. -/
set_option autoImplicit false
noncomputable section
namespace SynchronousBinary.Tsirelson.Word
open Filter

namespace PairApprox
variable {α β γ ζ ε C T S : ℝ} {K n k : ℕ}

lemma grid_bound (k : ℕ) (C : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ K : ℕ, 0 < K → K ≤ 2*n^k →
      ∀ δ : ℝ, 0 < δ → δ ≤ C/n → grid K * (2*δ) ≤ ε := by
  let B : ℕ := 9 * 16^(16^(k+2))
  obtain ⟨m,hm⟩ := exists_nat_gt ((B:ℝ)*(2*C)^2/ε^2)
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop m] with n hn hmn
  intro K hK hpoly δ hδ hd
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hδ' := (le_div_iff₀ hn').mp hd
  have hp : 2*K ≤ n^(k+2) := by
    rw [pow_add,mul_comm (n^k)]
    have h4 : 2*2 ≤ n^2 := by nlinarith
    exact (Nat.mul_le_mul_left 2 hpoly).trans (by rw [← mul_assoc]; gcongr)
  have he : (grid K : ℝ)^2 ≤ (B:ℝ)*n := by
    exact_mod_cast Sieve.interval_sq (K := 2*K) (k := k+2) (by positivity) (by omega) hp
  have hm' : (B:ℝ)*(2*C)^2 ≤ (n:ℝ)*ε^2 :=
    (div_le_iff₀ (by positivity)).mp (hm.le.trans (by exact_mod_cast hmn))
  have hh : (grid K : ℝ)*(2*C) ≤ ε*n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow ε]
    calc
      _ ≤ (B*n:ℝ)*(2*C)^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
      _ = ((B:ℝ)*(2*C)^2)*n := by ring
      _ ≤ ((n:ℝ)*ε^2)*n := mul_le_mul_of_nonneg_right hm' hn'.le
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ hn'
  rw [mul_assoc,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ' (by norm_num : (0:ℝ) ≤ 2))
    (Nat.cast_nonneg _)).trans hh

theorem simultaneous (k : ℕ) (C : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ α β γ ζ : ℝ, 0 < α → 0 < β → 0 < γ → 0 < ζ →
      GoodRatio k n C α β → GoodRatio k n C γ ζ → ∀ (T S : ℝ) (R : ℕ),
      ∃ x y : ℕ, R < x ∧ R < y ∧ Nat.Coprime x y ∧ |α*x-β*y-T| ≤ ε ∧
        ∀ R' : ℕ, PairApprox γ ζ S ε (x*y) R' := by
  obtain ⟨m,hm⟩ := exists_nat_gt (C/ε)
  filter_upwards [grid_bound k C hε,eventually_ge_atTop 1,eventually_ge_atTop m]
    with n hn hn' hmn
  intro α β γ ζ ha hb hg hz h₁ h₂ T S R
  have hfirst (K : ℕ) (hK : 0 < K) (hp : K ≤ 2*n^k) : PairApprox α β T ε K R := by
    rcases h₁ with h | ⟨A,B,δ,hA,hB,hc,_,hδ,hd,rfl,rfl⟩
    · exact irrational ha hb h hK hε
    · exact (first hA hB hc hK hδ).mono (hn K hK hp δ hδ hd)
  rcases h₂ with h | ⟨A,B,δ,hA,hB,hc,hp,hδ,hd,rfl,rfl⟩
  · obtain ⟨x,y,hx,hy,hc,_,he⟩ := hfirst 1 (by decide) (by
      have : 0 < n^k := pow_pos hn' k; omega)
    have hxy := Nat.mul_pos (Nat.zero_lt_of_lt hx) (Nat.zero_lt_of_lt hy)
    exact ⟨x,y,hx,hy,hc,he,fun _ => irrational hg hz h hxy hε⟩
  · obtain ⟨x,y,hx,hy,hc',hav,he⟩ := hfirst (2*(A*B)) (by positivity) (by omega)
    have hxy := Nat.mul_pos (Nat.zero_lt_of_lt hx) (Nat.zero_lt_of_lt hy)
    have hd' : δ ≤ ε := by
      apply hd.trans
      rw [div_le_iff₀ (by exact_mod_cast (show 0 < n from hn')),mul_comm]
      exact (div_le_iff₀ hε).mp (hm.le.trans (by exact_mod_cast hmn))
    exact ⟨x,y,hx,hy,hc',he,fun _ => (second hA hB hc hxy hδ hav).mono hd'⟩

end PairApprox
end SynchronousBinary.Tsirelson.Word
