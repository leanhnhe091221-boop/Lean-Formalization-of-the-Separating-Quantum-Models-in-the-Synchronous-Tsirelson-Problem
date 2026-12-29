import SynchronousBinary.Tsirelson.LocalChartVelocity
import SynchronousBinary.Tsirelson.FlowSectionChart

/-! Forward realization of the spectral tangent with a uniform second-order remainder. -/

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open AppendixB SynchronousBinary.Tsirelson.Physical

variable {V : Type} [CStarAlgebra V] {E : Ix → Ix → V}

open Matrix Response

lemma eigenBlock_b (U : Mat5) (hU : Uᵀ*U = 1) : (eigenBlock U hU).b = 4/5 := by
  change Band.bPhys 2 = _
  norm_num [Band.bPhys,Rigid.size]

namespace Coords
variable (d : Coords E) (U : Mat5) (hU : Uᵀ*U = 1)

lemma q_real (t : ℝ) (X : V) : d.q (t • X) = t • d.q X :=
  Rigid.map_real d.q.toStarAlgHom _ _

lemma q_eigen (h : Uᵀ*U = 1) (i : Fin 4) :
    d.q (d.base (eigenTuple U i)) = ((eigenBlock U h).frame d.a.A).s i :=
  d.q_base _

include hU

lemma symmetries_base : Symmetries (fun i => d.base (eigenTuple U i)) := by
  intro i
  have hi : Function.Injective d.q := d.q.injective
  constructor
  · apply hi
    rw [map_star,d.q_eigen U hU,Frame.star_s]
  · apply hi
    rw [map_mul,d.q_eigen U hU,Frame.sq_s,map_one]

lemma base_sum : (∑ i, d.base (eigenTuple U i)) = (4/5 : ℝ) • (1:V) := by
  apply (show Function.Injective d.q from d.q.injective)
  have hb := ((eigenBlock U hU).frame d.a.A).base
  have hw (i) : ((eigenBlock U hU).frame d.a.A).w i = 1 := rfl
  have hc : ((eigenBlock U hU).frame d.a.A).b = 4/5 := eigenBlock_b U hU
  simp only [hw,one_smul,hc] at hb
  simp only [map_sum,d.q_eigen U hU,d.q_real,map_one,hb]

lemma tangent_remainder (S : V) (X : V) (t : ℝ) (i : Fin 4) :
    ‖S - d.base (eigenTuple U i) - t • d.vel (eigenVelocity U hU) X i‖ =
      ‖d.q S - ((eigenBlock U hU).frame d.a.A).s i -
        amplify ((eigenBlock U hU).velocity i) (t • d.q X)‖ := by
  rw [← StarAlgEquiv.norm_map d.q, map_sub,map_sub,d.q_real,d.vel_eq,d.q_eigen U hU,map_smul]

end Coords


theorem chart_forward (U : Mat5) (hU : Uᵀ * U = 1) :
    ∃ H ε : ℝ, 0 < H ∧ 0 < ε ∧ ∀ {B : Type} [CStarAlgebra B] {E : Ix → Ix → B}
      (d : Coords E) (X : B), IsSelfAdjoint X → (∑ i, units E X i i) = 0 →
      ∀ t : ℝ, 0 < t → t * ‖X‖ < ε →
      ∃ S : Fin 4 → B, Symmetries S ∧ (∑ i, S i) = affine (4/5) t X ∧
        ∀ i, ‖S i - d.base (eigenTuple U i) - t • d.vel (eigenVelocity U hU) X i‖ ≤
          H * (t * ‖X‖)^2 := by
  let p := eigenBlock U hU
  obtain ⟨H,ε,hH,hε,h⟩ := p.family.chart_bounds p.family_orbit
  refine ⟨H,ε,hH,hε,?_⟩
  intro B _ E d X hx hx0 t ht he
  have hn : ‖t • d.q X‖ = t * ‖X‖ := by
    rw [norm_smul,StarAlgEquiv.norm_map,Real.norm_eq_abs,abs_of_pos ht]
  have hs : star (t • d.q X) = t • d.q X := by
    rw [star_smul,star_trivial,←map_star,hx.star_eq]
  have he' : (p.frame d.a.A).E (t • d.q X) = 0 := by
    change amplify Physical.E (t • d.q X) = 0
    rw [map_smul,(d.e_iff _).mpr hx0,smul_zero]
  obtain ⟨T,hT,hSum,hD⟩ := (h d.a).1 (t • d.q X) (hn.trans_lt he) hs he'
  let S := fun i => d.q.symm (T i)
  have hq (i) : d.q (S i) = T i := d.q.apply_symm_apply _
  have hi : Function.Injective d.q := d.q.injective
  refine ⟨S, ?_, ?_, ?_⟩
  · intro i
    constructor
    · apply hi
      rw [map_star,hq,(hT i).1]
    · apply hi
      rw [map_mul,hq,map_one,(hT i).2]
  · apply hi
    have hw (i) : p.family.w i = 1 := rfl
    have hb : p.family.b = 4/5 := eigenBlock_b U hU
    simp only [hw,hb,one_smul] at hSum
    simpa only [map_sum,hq,affine,Complex.coe_smul,map_add,d.q_real,map_one] using hSum
  · intro i
    rw [d.tangent_remainder U hU,hq]
    have hd : ‖T i - (p.frame d.a.A).s i -
        bracket ((p.frame d.a.A).T i (t • d.q X) +
          (1/2:ℝ) • (p.frame d.a.A).C 0 (t • d.q X)) ((p.frame d.a.A).s i)‖ ≤
        H * ‖t • d.q X‖^2 := hD i
    rw [frame_velocity p d.a,hn] at hd
    exact hd

end SynchronousBinary.Tsirelson.Dual.Clusters
