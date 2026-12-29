import SynchronousBinary.Tsirelson.DistancesLimit
import SynchronousBinary.Tsirelson.BandParameters

/-! Specialization of the kernel limits to the physical chains of (14.1).
The common scalar contribution is subtracted in each of the three cases. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology Matrix
set_option maxHeartbeats 1000000

theorem kernelPair_comm {n : ℕ} (x y : Fin (2*n+1) → ℝ) (Λ : ℝ) :
    kernelPair x y Λ = kernelPair y x Λ := by
  rw [kernelPair,kernelPair,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (x j ^ 2), max_comm]

namespace Distances

variable {L γ : ℝ} {k m : ℕ → ℕ} {u v : ℤ → ℝ}
    {x y : ∀ a, Fin (dim a) → ℝ}

theorem physical_growth (hl : 0 < L) : Growth (fun a => 2*a) (scale L) L := by
  refine ⟨dim_top,scale_pos L,?_,scale_inv hl⟩
  simpa only [inv_div,div_one,dim] using (scale_ratio hl).inv₀ (by positivity)

theorem central_density : Density (fun a => 2*a) (fun a => 2*a) (1/2) := by
  have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop dim_top)).div_const 2
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards with a
  simp only [dim]
  field_simp
  push_cast
  ring

theorem physical_central (hl : 0 < L)
    (hx : Localized x (fun a => 2*a) u) (hy : Localized y (fun a => 2*a) v) :
    Tendsto (fun a => kernelPair (x a) (y a) (scale L a) - (L/4+1)) atTop
      (𝓝 ((∑' p : ℤ × ℤ, AppendixB.pathTerm u v p.1 p.2) + (L/4-1))) := by
  have h := central_limit (physical_growth hl) hx hy central_density (by norm_num) (by norm_num)
    (Eventually.of_forall (fun a => by omega))
  convert h.sub_const (L/4+1) using 2
  rw [centralParity_eq]
  ring

theorem physical_cut (hl : 20 < L) (hγ : 0 < γ) (hγ' : γ < 1)
    (hx : Localized x k u) (hy : Localized y m v)
    (hm : Tendsto (fun a => (m a:ℝ) / (dim a:ℝ)) atTop (𝓝 (3/4 - (1-γ)/L)))
    (hsep : ∀ D : ℕ, ∀ᶠ a in atTop, k a + D ≤ m a)
    (hp : ∀ᶠ a in atTop, m a % 2 = 0)
    (hv : ∀ i, i % 2 = 1 → v i = 0) :
    Tendsto (fun a => kernelPair (x a) (y a) (scale L a) - (L/4+1)) atTop (𝓝 (-γ)) := by
  obtain ⟨ht,ht',he,_⟩ := cut_and_end L γ hl hγ hγ'
  have h := mixed_limit (physical_growth (show 0 < L by linarith)) hx hy
    (t:=3/4 - (1-γ)/L) hm (by linarith) (by linarith) hsep hp hv
  simpa only [show oddMass 0 = 0 by norm_num [oddMass],zero_add,he] using h.sub_const (L/4+1)

theorem physical_end (hl : 0 < L)
    (hx : Localized x k u) (hy : Localized y m v)
    (hm : Tendsto (fun a => (m a:ℝ) / (dim a:ℝ)) atTop (𝓝 (3/4)))
    (hsep : ∀ D : ℕ, ∀ᶠ a in atTop, k a + D ≤ m a)
    (hp : ∀ᶠ a in atTop, m a % 2 = 1)
    (hv : ∀ i, i % 2 = 1 → v i = 0) :
    Tendsto (fun a => kernelPair (x a) (y a) (scale L a) - (L/4+1)) atTop (𝓝 0) := by
  have h := mixed_limit (physical_growth hl) hx hy (t:=3/4) hm (by norm_num)
    (by norm_num) hsep hp hv
  convert h.sub_const (L/4+1) using 2
  rw [show oddMass 1 = 1 by norm_num [oddMass]]
  ring

/-- Restore the first two terms of (13.5) at the parameters constructed in §14. -/
theorem physical_exact (hl : 0 < L)
    (hx : Localized x k u) (hy : Localized y m v) :
    ∀ᶠ a in atTop,
    let X := vecMulVec (x a) (x a)
    let Y := vecMulVec (y a) (y a)
    let Z := selected (bPhys (2*a)) (1/scale L a)
    (Z.lam * trace (chainP X * chainP Y) + Z.nu * trace (chainQ X * chainQ Y)) /
        (2*Z.lam) - Z.nu / (2*Z.lam) = kernelPair (x a) (y a) (scale L a) := by
  filter_upwards [(physical_parameters hl).exact_eq] with a ha
  exact chain_kernel_rank_one (n := 2*a) (x a) (y a) (hx.unit a) (hy.unit a) ha.1 ha.2.1

end Distances
end SynchronousBinary.Tsirelson.Band
