import SynchronousBinary.Tsirelson.DistancesRoots

/-! The unrotated square-root derivatives vanish in the normalized
bilinear coefficient. The estimate is uniform over all unit vectors. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band.Distances
open Filter Topology Matrix Response
open Rigid (Site)
set_option maxHeartbeats 1200000

variable {n : ℕ}

def jMat (n : ℕ) (X : Mat (2*n+1)) := chainJ (DPhys n) X
def tMat (n : ℕ) (X : Mat (2*n+1)) := rootT (DPhys n) (TPhys n) X
def rMat (n : ℕ) (X : Mat (2*n+1)) := rootR (bPhys n) (DPhys n) (RPhys n) X

def rootPart (n : ℕ) (z : Param) (X Y : Mat (2*n+1)) :=
  (z.p * trace (X * (tMat n Y + tMat n Y)) + z.q * trace (X * (rMat n Y + rMat n Y)) -
    2*z.h * trace (tMat n X * bracket (jMat n Y) (RPhys n)) +
    2*z.h * trace (bracket (jMat n X) (TPhys n) * rMat n Y)) / (2*z.lam)

theorem rootPart_scaled (z : Param) (X Y : Mat (2*n+1)) :
    let b := bPhys n
    rootPart n z X Y =
      z.p / (b*z.lam) * trace ((b • tMat n Y) * X) +
      z.q / (b*z.lam) * trace ((b • rMat n Y) * X) -
      z.h / (b^2*z.lam) * trace ((b • tMat n X) * bracket (b • jMat n Y) (RPhys n)) +
      z.h / (b^2*z.lam) * trace ((b • rMat n Y) * bracket (b • jMat n X) (TPhys n)) := by
  dsimp only
  rw [rootPart,mul_add,mul_add,trace_add,trace_add,trace_mul_comm X (tMat n Y),
    trace_mul_comm X (rMat n Y),trace_mul_comm (bracket (jMat n X) (TPhys n)) (rMat n Y)]
  simp only [bracket, smul_mul_assoc,mul_smul_comm,← smul_sub,trace_smul,smul_eq_mul]
  have hb := bPhys_pos n
  by_cases hl : z.lam = 0
  · simp [hl]
  field_simp
  ring

theorem root_squeeze {f : ℕ → ℝ} (c : ℝ)
    (h : ∀ a, |f a| ≤ c * Real.sqrt (bPhys (2*a))) :
    Tendsto f atTop (𝓝 0) := by
  have ht := (bPhys_zero.sqrt).const_mul c
  rw [Real.sqrt_zero, mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ht.neg) ht
  · intro a
    exact (abs_le.mp (h a)).1
  · intro a
    exact (abs_le.mp (h a)).2

theorem root_limit {Z : ℕ → Param} {η : ℕ → ℝ}
    (hz : ParameterLimit (fun a => bPhys (2*a)) η Z)
    (x y : ∀ a, Fin (dim a) → ℝ) (hx : ∀ a, ∑ i, x a i ^ 2 = 1)
    (hy : ∀ a, ∑ i, y a i ^ 2 = 1) :
    Tendsto (fun a => rootPart (2*a) (Z a) (vecMulVec (x a) (x a))
      (vecMulVec (y a) (y a))) atTop (𝓝 0) := by
  let X a : Mat (2*(2*a)+1) := vecMulVec (x a) (x a)
  let Y a : Mat (2*(2*a)+1) := vecMulVec (y a) (y a)
  let b a := bPhys (2*a)
  have h₁ : Tendsto (fun a => trace ((b a • tMat (2*a) (Y a)) * X a)) atTop (𝓝 0) :=
    root_squeeze 2 (fun a => (sparse_rootT (n:=2*a) (hy a)).trace_bound (hx a)
      (controlled_outer _))
  have h₂ : Tendsto (fun a => trace ((b a • rMat (2*a) (Y a)) * X a)) atTop (𝓝 0) :=
    root_squeeze 2 (fun a => (sparse_rootR (n:=2*a) (hy a)).trace_bound (hx a)
      (controlled_outer _))
  have h₃ : Tendsto (fun a => trace ((b a • tMat (2*a) (X a)) *
      bracket (b a • jMat (2*a) (Y a)) (RPhys (2*a)))) atTop (𝓝 0) := by
    refine root_squeeze 8 fun a => ?_
    exact ((sparse_rootT (n:=2*a) (hx a)).bracket_bound (sparse_R _) (hy a)
      (controlled_J _)).trans (le_of_eq (by ring))
  have h₄ : Tendsto (fun a => trace ((b a • rMat (2*a) (Y a)) *
      bracket (b a • jMat (2*a) (X a)) (TPhys (2*a)))) atTop (𝓝 0) := by
    refine root_squeeze 8 fun a => ?_
    exact ((sparse_rootR (n:=2*a) (hy a)).bracket_bound (sparse_T _) (hx a)
      (controlled_J _)).trans (le_of_eq (by ring))
  have h := (((hz.p.mul h₁).add (hz.q.mul h₂)).sub (hz.h.mul h₃)).add (hz.h.mul h₄)
  simp only [mul_zero,add_zero,sub_zero] at h
  exact h.congr' (Eventually.of_forall fun a => (rootPart_scaled (Z a) (X a) (Y a)).symm)

end SynchronousBinary.Tsirelson.Band.Distances
