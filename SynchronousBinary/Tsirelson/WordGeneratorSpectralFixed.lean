import SynchronousBinary.Tsirelson.WordGeneratorSpectralContract
import SynchronousBinary.Tsirelson.WordGeneratorRules
import SynchronousBinary.Tsirelson.WordBilinear

/-! The physical generators are defined over the subfield containing
the weights and the two families of square roots. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Rotation
open Matrix Rigid Generator Physical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {n : ℕ} {L : Subfield ℝ} {σ : L ≃ₐ[ℚ] L}

structure FixedPair (σ : L ≃ₐ[ℚ] L) (p : Pair (Site n)) : Prop where
  u : Carries σ p.u p.u
  v : Carries σ p.v p.v
  x : ∀ i, Carries σ (p.x i) (p.x i)
  g : ∀ i, Carries σ (p.g i) (p.g i)

namespace FixedPair
variable {p : Pair (Site n)} (h : FixedPair σ p)
include h

lemma f (i : Site n) : Carries σ (p.f i) (p.f i) := by
  rw [Pair.f]
  exact Carries.ite _ (Carries.one σ)
    ((((h.x i).sq.add h.u.sq).sub h.v.sq).div (((Carries.two σ).mul h.u).mul (h.x i)))

lemma S : CarriesMat σ p.S p.S := by
  intro i j
  rw [p.S_apply]
  exact (Carries.ite _ (h.f i) (Carries.zero σ)).add (Carries.ite _ (h.g i) (Carries.zero σ))

lemma T : CarriesMat σ p.T p.T := by
  rw [Pair.T]
  exact CarriesMat.smul h.v.inv
    ((CarriesMat.diagonal h.x).sub (CarriesMat.smul h.u h.S))

variable {x y : Site n → ℝ} (hxy : ∀ i, Carries σ (x i) (y i))
include hxy
lemma relative (i : Site n) : Carries σ (Edge.relative p x i) (Edge.relative p y i) :=
  (hxy i).div (((Carries.two σ).mul h.u).mul (h.g i))

lemma common (i : Site n) : Carries σ (Edge.common p x i) (Edge.common p y i) :=
  ((h.u.mul (h.relative hxy i)).mul (h.f i)).neg.div (h.x i)

lemma A : CarriesMat σ (Edge.A p x) (Edge.A p y) := by
  intro i j
  exact Carries.ite (p.flip i = j) (h.relative hxy i) (Carries.zero σ)

lemma B : CarriesMat σ (Edge.B p x) (Edge.B p y) := by
  intro i j
  exact Carries.ite (p.flip i = j) (h.common hxy i) (Carries.zero σ)
end FixedPair

structure FixedWeights (σ : L ≃ₐ[ℚ] L) (q : Weights n) : Prop where
  first : FixedPair σ q.first
  second : FixedPair σ q.second

lemma fixedWeights {q : Weights n} (hu : Carries σ q.u q.u) (hv : Carries σ q.v q.v)
    (hw : Carries σ q.w q.w) (hz : Carries σ q.z q.z)
    (hs : q.sign = -1) (hg : ∀ i, Carries σ (q.first.g i) (q.first.g i))
    (hf : ∀ i, Carries σ (q.second.g i) (q.second.g i)) : FixedWeights σ q := by
  have hb : Carries σ q.b q.b := by
    have e : q.b = (q.u+q.v+q.w+(-1)*q.z)/((2*n+1 : ℕ) : ℝ) := by
      rw [← hs,← q.balance,mul_div_cancel_left₀ _ (by positivity)]
    rw [e]
    exact (((hu.add hv).add hw).add ((Carries.one σ).neg.mul hz)).div (Carries.nat σ _)
  have hx (i : Site n) : Carries σ (q.x i) (q.x i) := by
    rw [Weights.x,coord]
    exact Carries.ite _ ((hu.add hv).sub ((Carries.nat σ _).mul hb))
      ((((Carries.nat σ _).add (Carries.one σ)).mul hb).sub (hu.add hv))
  exact ⟨⟨hu,hv,hx,hg⟩,⟨hw,hz,fun i => hb.sub (hx i),hf⟩⟩

namespace CarriesMat
variable {X Y : Rigid.Mat n} (h : CarriesMat σ X Y)
include h

lemma center : CarriesMat σ (centered n X) (centered n Y) := by
  rw [centered_apply,centered_apply]
  exact h.sub (CarriesMat.smul (h.trace.div (Carries.nat σ _)) (CarriesMat.one σ))

lemma left (i : Site n) : Carries σ (leftVel n X i) (leftVel n Y i) := by
  change Carries σ (Band.chainP X i i) (Band.chainP Y i i)
  simp only [Band.chainP,diagonal_apply_eq]
  exact Carries.ite _ (Carries.sum _ (fun j => h j j)) (Carries.sum _ (fun j => h j j)).neg

lemma right (i : Site n) : Carries σ (rightVel n X i) (rightVel n Y i) :=
  (h i i).sub (h.left i)
end CarriesMat

namespace FixedWeights
variable {q : Weights n} (h : FixedWeights σ q)
include h

lemma W (i : Fin 4) : Carries σ (realW q i) (realW q i) := by
  fin_cases i
  · exact h.first.u
  · exact h.first.v
  · exact h.second.u
  · exact h.second.v

lemma S (i : Fin 4) : CarriesMat σ (realS q i) (realS q i) := by
  fin_cases i
  · exact h.first.S
  · exact h.first.T
  · exact h.second.S
  · exact h.second.T

lemma T {X Y : Rigid.Mat n} (hxy : CarriesMat σ X Y) (i : Fin 4) :
    CarriesMat σ (Generator.T q i X) (Generator.T q i Y) := by
  have hj : CarriesMat σ (J q X) (J q Y) := by
    intro i j
    exact (hxy i j).div ((h.first.x i).sub (h.first.x j))
  fin_cases i
  · exact (h.first.A hxy.center.left).add (h.first.B hxy.center.left)
  · exact h.first.B hxy.center.left
  · exact ((h.second.A hxy.center.right).add (h.second.B hxy.center.right)).add hj
  · exact (h.second.B hxy.center.right).add hj
end FixedWeights
end SynchronousBinary.Tsirelson.Word.Rotation
