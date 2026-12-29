import SynchronousBinary.Tsirelson.FlowSectionVaryingPaths

/-! Exact endpoint statements from one component of the simultaneous
residual equation. No coordinate-dependent neighborhood is used. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow
open Filter Topology
local notation "I" => unitInterval
set_option maxHeartbeats 1100000
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [ContinuousStar A]
  [CompleteSpace A] [StarModule ℝ A]

theorem transport_component (F : Frame A) (x : A) (v g u : C(I,A))
    (hx : F.E x = 0) (hs : star x = x) (hv : star v = v) (hg : star g = -g)
    (hr : (frame F).residual (J A) (σ A) (ContinuousMap.const I x,v,g) = 0)
    (hgood : (frame F).Good (ContinuousMap.const I x + J A v))
    (hu : IsUnit u) (he : u = 1 + J A (u * g)) :
    star (u 1) * u 1 = 1 ∧ u 1 * star (u 1) = 1 ∧
      star ((ContinuousMap.const I x + J A v) 1) = (ContinuousMap.const I x + J A v) 1 ∧
      F.Good ((ContinuousMap.const I x + J A v) 1) ∧
      u 1 * F.mu ((ContinuousMap.const I x + J A v) 1) * star (u 1) = x := by
  let f := frame F
  let a := ContinuousMap.const I x
  let y := a + J A v
  have ea : f.E a = 0 := ContinuousMap.ext fun _ => hx
  have sa : star a = a := ContinuousMap.ext fun _ => hs
  have ev : v = f.P (f.rhsV (σ A) (f.X (J A) (a,v,g)) (f.P v) (f.P g)) :=
    sub_eq_zero.mp (congrArg Prod.fst hr)
  have eg : g = f.rhsG (σ A) (f.X (J A) (a,v,g)) (f.P v) (f.P g) :=
    sub_eq_zero.mp (congrArg Prod.snd hr)
  have ev0 : f.E v = 0 := by rw [ev,Frame.E_P]
  have eσ : ∀ z, σ A (f.E z) = f.E (σ A z) := σ_E F
  have eJ : ∀ z, J A (f.E z) = f.E (J A z) := J_E F
  have eg0 : f.E g = 0 := by
    rw [eg,Frame.rhsG,map_add,←eσ,map_add f.E,map_add f.E,Frame.E_P,
      Frame.E_B,Frame.C,Frame.D,Frame.E_adjoint,Frame.E_adjoint]
    simp
  have ex0 : f.E y = 0 := by rw [show y = a + J A v from rfl,map_add,ea,←eJ,ev0,map_zero,zero_add]
  have px : f.X (J A) (a,v,g) = y := by
    change f.P y = _
    rw [Frame.P_def,ex0,sub_zero]
  have pv : f.P v = v := by rw [Frame.P_def,ev0,sub_zero]
  have pg : f.P g = g := by rw [Frame.P_def,eg0,sub_zero]
  rw [px,pv,pg] at ev eg
  have hstar : star y = y := by simp only [y,star_add,sa,←J_star,hv]
  have h1 : u 0 = 1 := by rw [he]; simp
  have hd : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (extend u) (extend u t * extend g t) t := by
    intro t ht
    nth_rw 1 [he]
    exact (hasDerivAt_J (u*g) t ht).const_add 1
  have uni := unitary_of_skew hu h1 hd hg
  have hz : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (extend y) (extend v t) t := by
    intro t ht
    simpa only [zero_add] using! (hasDerivAt_const t x).add (hasDerivAt_J v t ht)
  have eq := complete_equation F hgood ex0 ev0 eg (f.rhsV (σ A) y v g) rfl ev
  have ht := transport_moment F u g y v hd hg hz h1 hgood eq
  exact ⟨ContinuousMap.ext_iff.mp uni.1 1, ContinuousMap.ext_iff.mp uni.2 1,
    ContinuousMap.ext_iff.mp hstar 1, good_apply F hgood 1, ht.trans (by simp [y,a])⟩

end SynchronousBinary.Tsirelson.Response.Flow
