import SynchronousBinary.Tsirelson.FlowSectionProduct
import SynchronousBinary.Tsirelson.PhysicalFrame

/-! All amplifications of a physical frame, with common bounds. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Response.Flow.Family
open scoped ENNReal

variable {ι : Type*} {A : ι → Type*}
  [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)]
  [∀ j, NormOneClass (A j)] [∀ j, NormedStarGroup (A j)]

theorem orbit_product (D : Family A) (ho : ∀ j, (D.F j).OrbitExact) :
    D.product.OrbitExact := by
  intro v ht hw
  let g := -(∑ i, D.w i • D.product.U i (v i))
  have hg (j : ι) : (D.F j).E (g j) = 0 ∧
      ∀ i, bracket (g j) ((D.F j).s i) = v i j := by
    have ht' (i : Fin 4) :
        (D.F j).s i * v i j + v i j * (D.F j).s i = 0 :=
      congrArg (fun x : lp A ∞ => x j) (ht i)
    have hw' : (∑ i, (D.F j).w i • v i j) = 0 := by
      have e := congrArg (fun x : lp A ∞ => x j) hw
      rw [sum_apply, product_w, ← D.hw j] at e
      exact e
    obtain ⟨a, ha, hb⟩ := ho j (fun i => v i j) ht' hw'
    have he : g j = a := by
      have hu := (D.F j).dual a
      simp only [hb, ha, zero_sub] at hu
      change -((∑ i, D.w i • D.product.U i (v i)) j) = a
      rw [sum_apply, ← D.hw j]
      exact neg_eq_iff_eq_neg.mpr hu
    rw [he]
    exact ⟨ha,hb⟩
  exact ⟨g,lp.ext (funext fun j => (hg j).1),fun i => lp.ext (funext fun j => (hg j).2 i)⟩

end SynchronousBinary.Tsirelson.Response.Flow.Family

namespace SynchronousBinary.Tsirelson.Physical
open Response

structure Aux where
  A : Type
  [alg : CStarAlgebra A]
  [ord : PartialOrder A]
  [sor : StarOrderedRing A]
  [nt : Nontrivial A]

attribute [instance] Aux.alg Aux.ord Aux.sor Aux.nt

def Block.bound (p : Block (Fin 5)) : ℝ :=
  1 + mass E (ι := Fin 5) + ∑ i, (mass (p.T i) + mass (p.U i))

def Block.family (p : Block (Fin 5)) :
    Flow.Family (fun a : Aux => Big (Fin 5) a.A) where
  F a := p.frame a.A
  w := p.w
  b := p.b
  hw _ := rfl
  hb _ := rfl
  K := p.bound
  hK := by unfold bound mass; positivity
  hs a i := by
    have he : ‖star ((p.frame a.A).s i) * (p.frame a.A).s i‖ =
        ‖(p.frame a.A).s i‖ * ‖(p.frame a.A).s i‖ := CStarRing.norm_star_mul_self
    rw [(p.frame a.A).star_s, (p.frame a.A).sq_s, norm_one] at he
    refine le_trans (b := 1) (by nlinarith) ?_
    unfold bound mass
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  hE a := by
    refine (norm_amplify E).trans ?_
    unfold bound mass
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  hT a i := by
    refine (norm_amplify (p.T i)).trans ?_
    unfold bound
    refine le_trans ?_ (le_add_of_nonneg_left (by unfold mass; positivity))
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => mass (p.T i) + mass (p.U i))
      (fun _ _ => by unfold mass; positivity) (Finset.mem_univ i))
    exact le_add_of_nonneg_right (by unfold mass; positivity)
  hU a i := by
    refine (norm_amplify (p.U i)).trans ?_
    unfold bound
    refine le_trans ?_ (le_add_of_nonneg_left (by unfold mass; positivity))
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => mass (p.T i) + mass (p.U i))
      (fun _ _ => by unfold mass; positivity) (Finset.mem_univ i))
    exact le_add_of_nonneg_left (by unfold mass; positivity)

theorem Block.family_orbit (p : Block (Fin 5)) : p.family.product.OrbitExact :=
  p.family.orbit_product (fun a => p.orbit_exact a.A)

end SynchronousBinary.Tsirelson.Physical
