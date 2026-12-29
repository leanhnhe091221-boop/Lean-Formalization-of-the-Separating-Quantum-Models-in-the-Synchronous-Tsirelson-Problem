import SynchronousBinary.Tsirelson.BandHessian
import SynchronousBinary.Tsirelson.ThresholdShape

/-! The six physical coefficients of §13.1 and their elimination in the
coordinates of (14.1). The two contrasts and their product use the order
of the alternating pairs (0,1) and (2,3). -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band

abbrev Edges := Fin 4 → Fin 4 → ℝ

def meanCross (c : Edges) := (c 0 2 + c 0 3 + c 1 2 + c 1 3) / 4
def leftCross (c : Edges) := (c 0 2 + c 0 3 - c 1 2 - c 1 3) / 4
def rightCross (c : Edges) := (c 0 2 - c 0 3 + c 1 2 - c 1 3) / 4
def mixedCross (c : Edges) := (c 0 2 - c 0 3 - c 1 2 + c 1 3) / 4
def leftEdge (c : Edges) := c 0 1 - meanCross c
def rightEdge (c : Edges) := c 2 3 - meanCross c

theorem cross_inverse (c : Edges) :
    c 0 2 = meanCross c + leftCross c + rightCross c + mixedCross c ∧
    c 0 3 = meanCross c + leftCross c - rightCross c - mixedCross c ∧
    c 1 2 = meanCross c - leftCross c + rightCross c - mixedCross c ∧
    c 1 3 = meanCross c - leftCross c - rightCross c + mixedCross c := by
  simp only [meanCross,leftCross,rightCross,mixedCross]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

def cPhys (r₁ r₂ r₃ r₄ α : ℝ) : Edges :=
  let r := ![r₁,r₂,r₃,r₄]
  fun i j => Threshold.interaction α (r₁+r₂) (r i) (r j)

def c₀Phys (r₁ r₂ r₃ r₄ α : ℝ) := meanCross (cPhys r₁ r₂ r₃ r₄ α)
def lamPhys (r₁ r₂ r₃ r₄ α : ℝ) := leftEdge (cPhys r₁ r₂ r₃ r₄ α)
def nuPhys (r₁ r₂ r₃ r₄ α : ℝ) := rightEdge (cPhys r₁ r₂ r₃ r₄ α)
def pPhys (r₁ r₂ r₃ r₄ α : ℝ) := leftCross (cPhys r₁ r₂ r₃ r₄ α)
def qPhys (r₁ r₂ r₃ r₄ α : ℝ) := rightCross (cPhys r₁ r₂ r₃ r₄ α)
def hPhys (r₁ r₂ r₃ r₄ α : ℝ) := mixedCross (cPhys r₁ r₂ r₃ r₄ α)

theorem c₀Phys_eq (w x y α : ℝ) :
    c₀Phys (1+x) (1-x) (w+y) (w-y) α =
      α*w+(x^2-1)*(w^2-2*w+y^2) := by
  simp [c₀Phys,meanCross,cPhys,Threshold.interaction]
  ring

theorem lamPhys_eq (w x y α : ℝ) :
    lamPhys (1+x) (1-x) (w+y) (w-y) α =
      (1-x^2)*(α+(1-x^2)) - c₀Phys (1+x) (1-x) (w+y) (w-y) α := by
  unfold lamPhys leftEdge c₀Phys
  congr 1
  simp [cPhys,Threshold.interaction]
  ring

theorem nuPhys_eq (w x y α : ℝ) :
    nuPhys (1+x) (1-x) (w+y) (w-y) α =
      (w^2-y^2)*(α+(w-2)^2-y^2) - c₀Phys (1+x) (1-x) (w+y) (w-y) α := by
  unfold nuPhys rightEdge c₀Phys
  congr 1
  simp [cPhys,Threshold.interaction]
  ring

theorem pPhys_eq (w x y α : ℝ) :
    pPhys (1+x) (1-x) (w+y) (w-y) α =
      α*x*w := by
  simp [pPhys,leftCross,cPhys,Threshold.interaction]
  ring

theorem qPhys_eq (w x y α : ℝ) :
    qPhys (1+x) (1-x) (w+y) (w-y) α =
      (α+2*(w-1)*(x^2-1))*y := by
  simp [qPhys,rightCross,cPhys,Threshold.interaction]
  ring

theorem hPhys_eq (w x y α : ℝ) :
    hPhys (1+x) (1-x) (w+y) (w-y) α =
      α*x*y := by
  simp [hPhys,mixedCross,cPhys,Threshold.interaction]
  ring

end SynchronousBinary.Tsirelson.Band
