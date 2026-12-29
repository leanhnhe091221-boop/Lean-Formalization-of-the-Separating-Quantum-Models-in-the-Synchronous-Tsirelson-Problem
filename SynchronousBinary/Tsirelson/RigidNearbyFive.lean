import SynchronousBinary.Tsirelson.RigidParameters
import SynchronousBinary.Tsirelson.ThresholdFiveFlow

/-! Specializing the threshold transfer to genuine case-I parameters. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open Filter Topology Threshold.Physical
open AppendixA (Matches pad8)

variable {m : ℕ} {j : Fin 8 → ℕ}

theorem WeightFamily.nearby_five (f : WeightFamily m)
    (h : ∀ k, DirectionsFive (f.weights k).a (f.weights k).b (f.weights k).h
      (f.weights k).g j) : NearbyFive m j :=
  ⟨_,_,fun k => (f.weights k).h,fun k => (f.weights k).g,f.limit_a,f.limit_b,
    fun k => ⟨(f.weights k).hb.ne',(f.good k).h_ne,(f.good k).g_ne,h k⟩⟩

theorem nearby_five_of_directions (hj : Legal (dim m) j)
    (h : ∀ (x : Fin 8 → ℝ) (p : Weights m), AlgebraicIndependent ℚ x →
      Matches p (pad8 x) → GoodWeights p → Word.signedGaps (diagonalQ p j) →
      DirectionsFive p.a p.b p.h p.g j) : NearbyFive m j := by
  obtain ⟨f⟩ := weight_family m
  exact f.nearby_five fun k => h _ _ (f.independent k) (f.match_params k) (f.good k) (f.signs hj k)

theorem physical_input_five_of_directions
    (h : ∀ᶠ m : ℕ in atTop, ∀ j, Legal (dim m) j →
      ∀ p : Weights m, GoodWeights p → Word.signedGaps (diagonalQ p j) →
        DirectionsFive p.a p.b p.h p.g j) : PhysicalInputFive := by
  filter_upwards [h] with m hm j hj
  exact nearby_five_of_directions hj fun _ p _ _ => hm j hj p

end SynchronousBinary.Tsirelson.Rigid
