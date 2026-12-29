import SynchronousBinary.Tsirelson.BandCommPolar

/-! All three off-diagonal limits for Lemma 15.1. These include the two
diagonal squares, the skew term, the edge commutators and all root derivatives. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.CommWindow
open Filter Topology Distances
set_option maxHeartbeats 1000000

variable {k m : ℕ → ℕ} {x y : ∀ a, Fin (dim a) → ℝ} {u v : Seq} {L γ : ℝ}

theorem polar_central (hl : 0 < L)
    (hx : Localized x (fun a => 2*a) u) (hy : Localized y (fun a => 2*a) v) :
    Tendsto (fun a => polarAt L a (x a) (y a)) atTop
      (𝓝 (AppendixB.centralForm u v + (L/4-1))) := by
  have hp := physical_parameters hl
  have hxy := assemble_center hl hx hy (skew_central hp hx hy)
  have hyx := assemble_center hl hy hx (skew_central hp hy hx)
  convert assemble_polar hxy hyx using 2
  unfold AppendixB.centralForm
  ring

theorem polar_apart (hl : 0 < L) (hx : Localized x k u) (hy : Localized y m v)
    (hsep : Apart k m) {c : ℝ}
    (hp : Tendsto (fun a => kernelPair (x a) (y a) (scale L a) - (L/4+1)) atTop (𝓝 c)) :
    Tendsto (fun a => polarAt L a (x a) (y a)) atTop (𝓝 c) :=
  assemble_apart hl hx hy hsep hp
    (skew_apart (physical_parameters hl) hx hy hsep)
    (skew_apart (physical_parameters hl) hy hx hsep.symm)

theorem polar_cut (hl : 20 < L) (hγ : 0 < γ) (hγ' : γ < 1)
    (hx : Localized x k u) (hy : Localized y m v)
    (hm : Tendsto (fun a => (m a:ℝ) / (dim a:ℝ)) atTop (𝓝 (3/4 - (1-γ)/L)))
    (hsep : ∀ D : ℕ, ∀ᶠ a in atTop, k a + D ≤ m a)
    (hp : ∀ᶠ a in atTop, m a % 2 = 0)
    (hv : ∀ i, i % 2 = 1 → v i = 0) :
    Tendsto (fun a => polarAt L a (x a) (y a)) atTop (𝓝 (-γ)) :=
  polar_apart (by linarith) hx hy (fun D => (hsep D).mono fun _ h => .inl h)
    (physical_cut hl hγ hγ' hx hy hm hsep hp hv)

theorem polar_end (hl : 0 < L)
    (hx : Localized x k u) (hy : Localized y m v)
    (hm : Tendsto (fun a => (m a:ℝ) / (dim a:ℝ)) atTop (𝓝 (3/4)))
    (hsep : ∀ D : ℕ, ∀ᶠ a in atTop, k a + D ≤ m a)
    (hp : ∀ᶠ a in atTop, m a % 2 = 1)
    (hv : ∀ i, i % 2 = 1 → v i = 0) :
    Tendsto (fun a => polarAt L a (x a) (y a)) atTop (𝓝 0) :=
  polar_apart hl hx hy (fun D => (hsep D).mono fun _ h => .inl h)
    (physical_end hl hx hy hm hsep hp hv)

end SynchronousBinary.Tsirelson.Band.CommWindow
