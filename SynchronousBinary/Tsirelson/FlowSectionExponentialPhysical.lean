import SynchronousBinary.Tsirelson.FlowSectionExponentialLocal
import SynchronousBinary.Tsirelson.FlowSectionPhysical

/-! Lemma 7.2 in the physical matrix family, using Hermitian coordinates
for both the section and the exponential conjugation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
namespace SynchronousBinary.Tsirelson.Physical.Generators
open Response NormedSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem hermitian {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {p : Block ι} (g : Generators p) (X : Big ι A)
    (hs : star X = -X) (hE : (g.frame A).E X = 0) :
    ∃ G : Big ι A, ‖G‖ = ‖X‖ ∧ star G = G ∧ (g.frame A).E G = 0 ∧ Complex.I • G = X := by
  refine ⟨(-Complex.I) • X,?_,?_,?_,?_⟩
  · rw [norm_smul,norm_neg,Complex.norm_I,one_mul]
  · rw [star_smul,star_neg,Complex.star_def,Complex.conj_I,neg_neg,hs,smul_neg,neg_smul]
  · change amplifyₗ E ((-Complex.I) • X) = 0
    change amplifyₗ E X = 0 at hE
    rw [map_smul,hE,smul_zero]
  · rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

/-- The common radius, first three derivative bounds and inverse radius
work simultaneously for all bounded choices of physical data and auxiliaries. -/
theorem lemma_7_2 {J : Type*} (p : J → Block ι) (g : ∀ j, Generators (p j))
    (A : J → Type*) [∀ j, CStarAlgebra (A j)] [∀ j, PartialOrder (A j)]
    [∀ j, StarOrderedRing (A j)] [∀ j, Nontrivial (A j)]
    (K : ℝ) (h1 : 1 ≤ K) (hw : ∀ j i, |(p j).w i| ≤ K)
    (hE : mass (E (ι := ι)) ≤ K) (hT : ∀ j i, mass ((g j).T i) ≤ K)
    (hU : ∀ j i, mass ((g j).U i) ≤ K) :
    ∃ (L : ∀ j, Fin 4 → Big ι (A j) → Big ι (A j)) (r C H : ℝ),
      0 < r ∧ 0 < C ∧ 0 < H ∧ (varying p g A K h1 hw hE hT hU).SectionBounds L 3 r C H ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ j, ∀ Y : Fin 4 → Big ι (A j),
        (∀ i, ‖Y i - ((g j).frame (A j)).s i‖ < δ) →
        (∀ i, star (Y i) = Y i ∧ Y i * Y i = 1) →
        ∃ x G : Big ι (A j), ‖x‖ < ε ∧ ‖G‖ < ε ∧
          star x = x ∧ ((g j).frame (A j)).E x = 0 ∧
          star G = G ∧ ((g j).frame (A j)).E G = 0 ∧
          ∀ i, Y i = exp (Complex.I • G) * L j i x * exp (-(Complex.I • G)) := by
  obtain ⟨L,r,C,H,hr,hC,hH,hb,hc⟩ :=
    (varying p g A K h1 hw hE hT hU).uniform_exp_chart
      (varying_orbit p g A K h1 hw hE hT hU) 3
  refine ⟨L,r,C,H,hr,hC,hH,hb,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,hy⟩ := hc ε hε
  refine ⟨δ,hδ,fun j Y hn hs => ?_⟩
  obtain ⟨x,X,hx,hX,hxs,hxe,hXs,hXe,he⟩ := hy j Y hn hs
  obtain ⟨G,hG,hGs,hGe,hGX⟩ := hermitian (A := A j) (g j) X hXs hXe
  refine ⟨x,G,hx,hG.trans_lt hX,hxs,hxe,hGs,hGe,fun i => ?_⟩
  rw [hGX]
  exact he i

end SynchronousBinary.Tsirelson.Physical.Generators
