import SynchronousBinary.Tsirelson.LocalChartVelocity
import SynchronousBinary.Tsirelson.FlowSectionChart
import SynchronousBinary.Tsirelson.DualNear

/-! The inverse half of the physical chart in §16.3. The common
conjugation returned by the local inverse is pulled back to the original
algebra. It preserves every moment and every quadratic score. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open Matrix Response
open scoped ComplexOrder CStarAlgebra
open SynchronousBinary.Tsirelson.Physical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V : Type} [CStarAlgebra V] [PartialOrder V] [StarOrderedRing V]
    {E : Ix → Ix → V}

private theorem lift_conjugation (d : Coords E) (θ : V →ₚ[ℂ] ℂ)
    (cyc : ∀ a b, θ (a*b) = θ (b*a)) (u : Big (Fin 5) d.a.A)
    (hu : star u * u = 1) (hu' : u * star u = 1) :
    ∃ Φ : V ≃⋆ₐ[ℂ] V, (∀ y, d.q (Φ y) = star u * d.q y * u) ∧
      ∀ y, θ (Φ y) = θ y := by
  let v := d.q.symm (star u)
  have hv : star v * v = 1 := by
    simp only [v,← map_star,star_star,← map_mul,hu',map_one]
  have hv' : v * star v = 1 := by
    simp only [v,← map_star,star_star,← map_mul,hu,map_one]
  let w : unitary V := ⟨v,hv,hv'⟩
  refine ⟨Unitary.conjStarAlgAut ℂ V w,fun y => ?_,fun y => ?_⟩
  · change d.q (v * y * star v) = _
    rw [map_mul,map_mul,map_star]
    simp [v]
  · change θ (v * y * star v) = θ y
    rw [cyc _ (star v),← mul_assoc,hv,one_mul]

omit [PartialOrder V] [StarOrderedRing V] in
private theorem affine_image {A : Type} [CStarAlgebra A] (φ : V ≃⋆ₐ[ℂ] A) (t : ℝ) (X : V) :
    φ (affine (4/5) t X) = (4/5:ℝ) • (1:A) + t • φ X := by
  rw [affine,map_add,map_smul,map_one,map_smul,Complex.coe_smul,Complex.coe_smul]

private theorem eigen_b (U : Mat5) (hU : Uᵀ * U = 1) :
    (eigenBlock U hU).family.b = 4/5 := by
  change Band.bPhys 2 = 4/5
  norm_num [Band.bPhys,Rigid.size]

omit [PartialOrder V] [StarOrderedRing V] in
private theorem eigen_base (d : Coords E) (U : Mat5) (hU : Uᵀ * U = 1) (i : Fin 4) :
    d.q (d.base (eigenTuple U i)) = ((eigenBlock U hU).family.F d.a).s i :=
  d.q_base _

private theorem inverse_bound (d : Coords E) (U : Mat5) (hU : Uᵀ * U = 1)
    (T : Fin 4 → V) (X : V) (t H : ℝ) (ht : 0 < t)
    (h : ∀ i, ‖d.q (T i) - ((eigenBlock U hU).frame d.a.A).s i -
      bracket (((eigenBlock U hU).frame d.a.A).T i (t • d.q X) +
        (1/2:ℝ) • ((eigenBlock U hU).frame d.a.A).C 0 (t • d.q X))
        (((eigenBlock U hU).frame d.a.A).s i)‖ ≤ H * ‖t • d.q X‖^2) :
    ∀ i, ‖T i - d.base (eigenTuple U i) - t • d.vel (eigenVelocity U hU) X i‖ ≤
      H * (t * ‖X‖)^2 := by
  intro i
  have hi := h i
  rw [frame_velocity,map_smul,norm_smul,Real.norm_of_nonneg ht.le,StarAlgEquiv.norm_map] at hi
  rw [← StarAlgEquiv.norm_map d.q (T i - _ - _),map_sub,map_sub,eigen_base d U hU,
    ← Complex.coe_smul,map_smul,Complex.coe_smul,d.vel_eq U hU]
  exact hi

/-- The reverse Taylor estimate with an exact law for the recovered
coordinate and exact equality for every quadratic reflection objective. -/
theorem chart_inverse (U : Mat5) (hU : Uᵀ * U = 1) :
    ∃ H ε : ℝ, 0 < H ∧ 0 < ε ∧
    ∀ {V : Type} [CStarAlgebra V] [PartialOrder V] [StarOrderedRing V] [Nontrivial V]
      (θ : V →ₚ[ℂ] ℂ), (∀ a b, θ (a*b) = θ (b*a)) →
    ∀ (S : Fin 4 → V), Symmetries S → ∀ (Y : V), IsSelfAdjoint Y →
    ∀ t : ℝ, 0 < t → t * ‖Y‖ < ε → (∑ i, S i) = affine (4/5) t Y →
    ∃ (E : Ix → Ix → V) (d : Coords E) (X : V) (T : Fin 4 → V),
      IsSelfAdjoint X ∧ ‖X‖ ≤ ‖Y‖ ∧ (∑ i, units E X i i) = 0 ∧
      (∀ k : ℕ, (θ (X^k)).re = (θ (Y^k)).re) ∧
      (∀ K, objective K θ S = objective K θ T) ∧ Symmetries T ∧
      (∑ i, T i) = affine (4/5) t X ∧
      ∀ i, ‖T i - d.base (eigenTuple U i) - t • d.vel (eigenVelocity U hU) X i‖ ≤
        H * (t * ‖X‖)^2 := by
  let p := eigenBlock U hU
  obtain ⟨H,δ,hH,hδ,hchart⟩ := p.family.chart_bounds p.family_orbit
  obtain ⟨ε,hε,hu⟩ := near_units U hU δ hδ
  refine ⟨H,ε,hH,hε,?_⟩
  intro V _ _ _ _ θ cyc S hs Y hY t ht hε' hsum
  have hsmall : ‖(∑ i, S i) - (4/5:ℝ) • (1:V)‖ < ε := by
    rw [hsum,affine,Complex.coe_smul,Complex.coe_smul,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg ht.le]
    exact hε'
  obtain ⟨E,hE,hES⟩ := hu S hs hsmall
  obtain ⟨d⟩ := Coords.exists_of_units hE
  have hclose i : ‖d.q (S i) - (p.family.F d.a).s i‖ < δ := by
    rw [← eigen_base d U hU,← map_sub,StarAlgEquiv.norm_map,d.base_eq]
    exact hES i
  have hss i : star (d.q (S i)) = d.q (S i) ∧ d.q (S i)*d.q (S i) = 1 := by
    rw [← map_star,← map_mul,(hs i).1.star_eq,(hs i).2,map_one]
    exact ⟨rfl,rfl⟩
  obtain ⟨x,u,_,hx,hu₁,hu₂,hu₃,hb⟩ := (hchart d.a).2 (fun i => d.q (S i)) hclose hss
  obtain ⟨Φ,hΦ,hθ⟩ := lift_conjugation d θ cyc u hu₁ hu₂
  let X := Φ Y
  let T i := Φ (S i)
  have hT : ∑ i, T i = affine (4/5) t X := by
    unfold T X
    rw [← map_sum,hsum,affine,affine,map_add,map_smul,map_smul,map_one]
  have hw i : p.family.w i = 1 := rfl
  have hq : ∀ i, star u * d.q (S i) * u = d.q (T i) := fun i => (hΦ _).symm
  simp only [hw,one_smul,hq] at hu₃ hb
  have hx' : x = t • d.q X := by
    rw [← map_sum,hT,affine_image,show p.family.b = 4/5 from eigen_b U hU] at hu₃
    exact (add_left_cancel hu₃).symm
  rw [hx'] at hx
  simp only [hx'] at hb
  refine ⟨E,d,X,T,hY.map Φ,(StarAlgEquiv.norm_map Φ Y).le,?_,?_,?_,?_,hT,?_⟩
  · apply (d.e_iff X).mp
    rw [map_smul] at hx
    exact (smul_eq_zero.mp hx).resolve_left ht.ne'
  · intro k
    unfold X
    rw [← map_pow,hθ]
  · intro K
    simp only [objective,T,← map_mul,hθ]
  · intro i
    refine ⟨(hs i).1.map Φ,?_⟩
    unfold T
    rw [← map_mul,(hs i).2,map_one]
  · exact inverse_bound d U hU T X t H ht hb

end SynchronousBinary.Tsirelson.Dual.Clusters
