import SynchronousBinary.Tsirelson.FlowSectionAdjoint
import SynchronousBinary.Tsirelson.PhysicalFrame

/-! Amplification of the prescribed physical right inverse. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 320000
namespace SynchronousBinary.Tsirelson.Physical
open Matrix Response
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Generators
variable {p : Block ι} (g : Generators p)
variable [Nonempty ι]

/-- The amplified frame with the specified generators and their actual adjoints. -/
def frame (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Frame (Big ι A) where
  w := p.w
  b := p.b
  s i := tensor (p.s i) 1
  E := amplify E
  star_s := (p.frame A).star_s
  sq_s := (p.frame A).sq_s
  base := (p.frame A).base
  idem := (p.frame A).idem
  star_E := (p.frame A).star_E
  E_s := (p.frame A).E_s
  E_br := (p.frame A).E_br
  T i := amplify (g.T i)
  U i := amplify (g.U i)
  adj i := amplify_adj_bracket _ _ (g.adj i)
  E_U i X := by
    apply slice_ext
    intro φ
    rw [slice_amplify,slice_amplify,g.E_U,map_zero]
  star_T i := amplify_star _ (g.star_T i)
  star_U i := amplify_star _ (g.star_U i)
  lift X := by
    apply slice_ext
    intro φ
    simp only [map_sum,LinearMap.map_smul_of_tower,slice_D,slice_amplify,map_sub,g.lift]
  dual X := by
    apply slice_ext
    intro φ
    simp only [map_sum,LinearMap.map_smul_of_tower,slice_amplify,slice_D,map_sub,g.dual]


theorem orbit_exact (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    (g.frame A).OrbitExact := by
  intro V ht hw
  let G := -∑ i, p.w i • amplify (p.U i) (V i)
  have hG (φ : A →ₗ[ℂ] ℂ) : slice φ G = p.K (fun i => slice φ (V i)) := by
    simp only [G,map_neg,map_sum,LinearMap.map_smul_of_tower,slice_amplify,Block.K_apply]
  refine ⟨G,?_,?_⟩
  · change amplify E G = 0
    apply slice_ext
    intro φ
    rw [slice_amplify,hG,Block.E_K,map_zero]
  · intro i
    change bracket G (tensor (p.s i) 1) = V i
    apply slice_ext
    intro φ
    rw [slice_D,hG]
    apply p.orbit
    · intro j
      have h : tensor (p.s j) 1 * V j + V j * tensor (p.s j) 1 = 0 := ht j
      simpa only [map_add,slice_left,slice_right,map_zero] using congrArg (slice φ) h
    · change ∑ i, p.w i • V i = 0 at hw
      simpa only [map_sum,LinearMap.map_smul_of_tower,map_zero] using congrArg (slice φ) hw

end Generators
end SynchronousBinary.Tsirelson.Physical
