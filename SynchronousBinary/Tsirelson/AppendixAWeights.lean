import SynchronousBinary.Tsirelson.AppendixAArrays

/-! The canonical rigid weights associated to the eight parameters,
including exact constancy on a three-direction perturbation of the field. -/
noncomputable section
set_option maxHeartbeats 850000
namespace SynchronousBinary.Tsirelson.AppendixA
open Filter Topology
open SynchronousBinary.Tsirelson.Word
open scoped Classical
variable {n : ℕ} {p q : Rigid.Weights n} {x : GapVector}

/-- Outside the domain of case I use the existing equal-weight case II
tuple to make this a total function. All chart identities below are in case I. -/
def physicalWeights (n : ℕ) (x : GapVector) : Rigid.Weights n :=
  if h : ∃ p : Rigid.Weights n, Matches p (pad8 x) then h.choose else Rigid.caseII n

theorem Matches.unique (hp : Matches p (pad8 x)) (hq : Matches q (pad8 x)) : p = q := by
  have hu := hp.u.trans hq.u.symm
  have hv := hp.v.trans hq.v.symm
  have hw := hp.w.trans hq.w.symm
  have hz := hp.z.trans hq.z.symm
  have hb := hp.balance.symm.trans hq.balance
  have hs := hp.sign.trans hq.sign.symm
  cases p
  cases q
  simp only at hu hv hw hz hb hs
  subst_vars
  rfl

theorem Matches.physicalWeights_eq (h : Matches p (pad8 x)) :
    physicalWeights n x = p := by
  have he : ∃ q : Rigid.Weights n, Matches q (pad8 x) := ⟨p,h⟩
  rw [physicalWeights,dif_pos he]
  exact he.choose_spec.unique h

theorem AdmissibleAt.match_weights (h : AdmissibleAt n x) :
    Matches (physicalWeights n x) (pad8 x) := by
  obtain ⟨p,hp,_⟩ := h
  rw [hp.physicalWeights_eq]
  exact hp

theorem AdmissibleAt.admissible_weights (h : AdmissibleAt n x) :
    Rigid.Admissible (physicalWeights n x) := by
  obtain ⟨p,hp,ha⟩ := h
  rw [hp.physicalWeights_eq]
  exact ha

theorem physicalWeights_field (hp : Rigid.GoodWeights p) (a₂ a₁ u v z : ℝ) :
    physicalWeights n ![p.v,p.w,p.z,a₂,a₁,u,v,z] = p := by
  apply Matches.physicalWeights_eq
  exact ⟨hp.first,rfl,rfl,rfl,hp.sign,hp.pair_ne,rfl,rfl⟩

theorem physicalWeights_line (hp : Rigid.GoodWeights p) (u v z t : ℝ) :
    physicalWeights n ![p.v,p.w,p.z,1,-100,t*u,t*v,t*z] = p :=
  physicalWeights_field hp 1 (-100) (t*u) (t*v) (t*z)

theorem physicalWeights_diag (hp : Rigid.GoodWeights p) :
    physicalWeights n (Rigid.diagPoint p) = p := hp.diag_match.physicalWeights_eq

theorem canonical_arrays_near (f : Option (Fin 8) → Rigid.Site n)
    {U : GapVector → Rigid.Mat n}
    (h : ∀ᶠ y in 𝓝 x, AdmissibleAt n y)
    (hU : ∀ᶠ y in 𝓝 x, ContinuousAt U y) :
    ∀ᶠ y in 𝓝 x, ContinuousAt (arrayM (physicalWeights n) U f) y ∧
      ContinuousAt (arrayR (physicalWeights n) U f) y :=
  arrays_near f (h.mono fun _ hy => hy.match_weights) hU

end SynchronousBinary.Tsirelson.AppendixA
