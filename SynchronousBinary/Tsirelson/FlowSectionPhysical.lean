import SynchronousBinary.Tsirelson.FlowSectionGenerators
import SynchronousBinary.Tsirelson.FlowSectionVaryingChart

/-! Simultaneously amplify any bounded family of prescribed generators. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
namespace SynchronousBinary.Tsirelson.Physical
open Matrix Response
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Generators
variable [Nonempty ι] {J : Type*} (p : J → Block ι) (g : ∀ j, Generators (p j))
  (A : J → Type*) [∀ j, CStarAlgebra (A j)] [∀ j, PartialOrder (A j)]
  [∀ j, StarOrderedRing (A j)] [∀ j, Nontrivial (A j)]
  (K : ℝ) (h1 : 1 ≤ K) (hw : ∀ j i, |(p j).w i| ≤ K)
  (hE : mass (E (ι := ι)) ≤ K) (hT : ∀ j i, mass ((g j).T i) ≤ K)
  (hU : ∀ j i, mass ((g j).U i) ≤ K)

include h1 hw hE hT hU in
def varying : Flow.Varying (fun j => Big ι (A j)) where
  F j := (g j).frame (A j)
  K := K
  hK := zero_le_one.trans h1
  hw := hw
  hs j i := by
    have he : ‖star (((g j).frame (A j)).s i) * ((g j).frame (A j)).s i‖ =
        ‖((g j).frame (A j)).s i‖ * ‖((g j).frame (A j)).s i‖ :=
      CStarRing.norm_star_mul_self
    rw [((g j).frame (A j)).star_s, ((g j).frame (A j)).sq_s, norm_one] at he
    exact le_trans (b := 1) (by nlinarith) h1
  hE j := (norm_amplify E).trans hE
  hT j i := (norm_amplify ((g j).T i)).trans (hT j i)
  hU j i := (norm_amplify ((g j).U i)).trans (hU j i)

theorem varying_orbit (j : J) :
    ((varying p g A K h1 hw hE hT hU).F j).OrbitExact :=
  (g j).orbit_exact (A j)

end Generators
end SynchronousBinary.Tsirelson.Physical
