import SynchronousBinary.Tsirelson.BandKernel
import SynchronousBinary.Tsirelson.BandHessian

/-! Common windows for the translated eigenvectors in §§14–15. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology

/-- Translate a vector to the given site and extend by zero. -/
def shifted {d : ℕ} (x : Fin d → ℝ) (k : ℕ) (i : ℤ) : ℝ :=
  if h : 0 ≤ (k:ℤ)+i ∧ (k:ℤ)+i < d then x ⟨((k:ℤ)+i).toNat, by omega⟩ else 0

theorem shifted_eq {d : ℕ} (x : Fin d → ℝ) (k : ℕ) (i : ℤ) (j : Fin d)
    (hj : (k:ℤ)+i = j.val) : shifted x k i = x j := by
  rw [shifted,dif_pos (by omega)]
  congr
  simp [hj]

/-- Coordinate convergence after translation with no loss of mass. -/
structure Localized {d : ℕ → ℕ} (x : ∀ a, Fin (d a) → ℝ) (k : ℕ → ℕ)
    (u : ℤ → ℝ) : Prop where
  unit : ∀ a, ∑ i, (x a i)^2 = 1
  lim : ∀ i, Tendsto (fun a => shifted (x a) (k a) i) atTop (𝓝 (u i))
  norm : HasSum (fun i => (u i)^2) 1

def kernelPair {n : ℕ} (x y : Fin (2*n+1) → ℝ) (Λ : ℝ) : ℝ :=
  ∑ i, ∑ j, x i ^ 2 * y j ^ 2 * kernel n (max i.val j.val) Λ

def centralParity (u v : ℤ → ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, u p.1 ^ 2 * v p.2 ^ 2 * (if max p.1 p.2 % 2 = 1 then 1 else 0)

end SynchronousBinary.Tsirelson.Band
