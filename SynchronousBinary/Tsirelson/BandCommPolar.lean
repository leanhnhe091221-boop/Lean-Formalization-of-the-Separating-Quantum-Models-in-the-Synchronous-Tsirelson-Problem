import SynchronousBinary.Tsirelson.BandCommLimits
import SynchronousBinary.Tsirelson.BandPolar
import SynchronousBinary.Tsirelson.DistancesSkew

/-! Assembly of the unpolarized limit in (13.5) at the physical parameters. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.CommWindow
open Matrix Response Filter Topology Distances
set_option maxHeartbeats 1000000

def paramAt (L : ℝ) (a : ℕ) : Param := selected (bPhys (2*a)) (1/scale L a)

def rawAt (L : ℝ) (a : ℕ) (x y : Fin (dim a) → ℝ) :=
  let z := paramAt L a
  z.raw (2*a) (vecMulVec x x) (vecMulVec y y) / (2*z.lam) - z.nu / (2*z.lam) - (L/4+1)

def polarAt (L : ℝ) (a : ℕ) (x y : Fin (dim a) → ℝ) :=
  let z := paramAt L a
  z.polar (2*a) (vecMulVec x x) (vecMulVec y y) / (2*z.lam) - z.nu / (2*z.lam) - (L/4+1)

theorem polarAt_eq (L : ℝ) (a : ℕ) (x y : Fin (dim a) → ℝ) :
    polarAt L a x y = (rawAt L a x y + rawAt L a y x) / 2 := by
  simp only [polarAt,rawAt,Param.polar]
  ring

def skewAt (L : ℝ) (a : ℕ) (x y : Fin (dim a) → ℝ) :=
  skewPart (2*a) (paramAt L a) (vecMulVec x x) (vecMulVec y y)

variable {k m : ℕ → ℕ} {x y : ∀ a, Fin (dim a) → ℝ} {u v : Seq} {L γ : ℝ}

theorem assemble_raw (hl : 0 < L) (hx : Localized x k u) (hy : Localized y m v)
    {p q r : ℝ}
    (hp : Tendsto (fun a => kernelPair (x a) (y a) (scale L a) - (L/4+1)) atTop (𝓝 p))
    (hq : Tendsto (fun a => skewAt L a (x a) (y a)) atTop (𝓝 q))
    (hr : Tendsto (fun a => comm (paramAt L a) (2*a)
      (vecMulVec (x a) (x a)) (vecMulVec (y a) (y a)) /
      (2*(paramAt L a).lam)) atTop (𝓝 r)) :
    Tendsto (fun a => rawAt L a (x a) (y a)) atTop (𝓝 (p+q+r)) := by
  have hd := root_limit (physical_parameters hl) x y hx.unit hy.unit
  have h := ((hp.add hq).add hr).add hd
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [physical_exact hl hx hy] with a ha
  dsimp only at ha
  rw [←ha]
  have hh (i j r s b c d : ℝ) :
      i/b - c/b - d + (-j/b) + r/b + s/b = (i-j+r+s)/b - c/b - d := by ring
  exact hh _ _ _ _ _ _ _

theorem assemble_polar {p q : ℝ}
    (hxy : Tendsto (fun a => rawAt L a (x a) (y a)) atTop (𝓝 p))
    (hyx : Tendsto (fun a => rawAt L a (y a) (x a)) atTop (𝓝 q)) :
    Tendsto (fun a => polarAt L a (x a) (y a)) atTop (𝓝 ((p+q)/2)) := by
  simpa only [polarAt_eq] using (hxy.add hyx).div_const 2

theorem polarAt_comm (L : ℝ) (a : ℕ) (x y : Fin (dim a) → ℝ) :
    polarAt L a x y = polarAt L a y x := by
  rw [polarAt_eq,polarAt_eq L a y x,add_comm]

theorem assemble_center (hl : 0 < L) (hx : Localized x (fun a => 2*a) u)
    (hy : Localized y (fun a => 2*a) v)
    (hq : Tendsto (fun a => skewAt L a (x a) (y a)) atTop
      (𝓝 (5/8 * ∑' i, AppendixB.skewTerm u v i))) :
    Tendsto (fun a => rawAt L a (x a) (y a)) atTop
      (𝓝 (AppendixB.rawForm u v + (L/4-1))) := by
  have hn : Tendsto (fun a : ℕ => 2*a) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun a => by simp only [id]; omega) tendsto_id
  have hr := central hn (Eventually.of_forall (fun a => by omega)) (physical_parameters hl) hx hy
  have h := assemble_raw hl hx hy (physical_central hl hx hy) hq hr
  convert h using 2
  rw [rawForm_eq]
  ring

theorem assemble_apart (hl : 0 < L) (hx : Localized x k u) (hy : Localized y m v)
    (hsep : Apart k m) {c : ℝ}
    (hp : Tendsto (fun a => kernelPair (x a) (y a) (scale L a) - (L/4+1)) atTop (𝓝 c))
    (hq : Tendsto (fun a => skewAt L a (x a) (y a)) atTop (𝓝 0))
    (hq' : Tendsto (fun a => skewAt L a (y a) (x a)) atTop (𝓝 0)) :
    Tendsto (fun a => polarAt L a (x a) (y a)) atTop (𝓝 c) := by
  have h₁ := assemble_raw hl hx hy hp hq (separating (physical_parameters hl) hx hy hsep)
  have hp' : Tendsto (fun a => kernelPair (y a) (x a) (scale L a) - (L/4+1)) atTop (𝓝 c) :=
    hp.congr' (Eventually.of_forall (fun a => congrArg (fun t => t - (L/4+1))
      (kernelPair_comm (n := 2*a) (x a) (y a) (scale L a))))
  have h₂ := assemble_raw hl hy hx hp' hq' (separating (physical_parameters hl) hy hx hsep.symm)
  convert assemble_polar h₁ h₂ using 2
  ring

end SynchronousBinary.Tsirelson.Band.CommWindow
