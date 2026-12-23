import SynchronousBinary.Shared.Traces.NormalTracialMomentDefinitions
import SynchronousBinary.Shared.Traces.TracialGNSPositiveNormality
import SynchronousBinary.Shared.Traces.FiniteTracialMomentCorrespondence
import SynchronousBinary.Shared.Traces.TracialMomentConvexity

/-! Actual normal finite von Neumann moments coincide with the compact word-state
moment set; their finite-dimensional subset coincides with finite C-star trace models. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary
open scoped ComplexOrder
open TracialWords
variable {ι : Type}

theorem cstar_normal_tracial_realization {A : Type} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (h1 : τ 1=1)
    (htr : ∀ a b, τ (a*b)=τ (b*a)) (P : ι → A) (hP : ∀ i, IsStarProjection (P i)) :
    ∃ r : NormalTracialRealization (fun i j => (τ (P i*P j)).re),
      (FiniteDimensional ℂ A → FiniteDimensional ℂ r.algebra.toStarSubalgebra) := by
  have h := TracialGNS.exists_normal_finite_vonNeumann_extension τ htr
  rcases h with ⟨M,ν,π,hν1,hcyc,hfaith,hnormal,_,hfin,hpres,_,hdim⟩
  let r : NormalTracialRealization (fun i j => (τ (P i*P j)).re) :=
    { Hilbert := τ.GNS
      algebra := M
      trace := ν
      normalized := hν1.trans h1
      cyclic := hcyc
      faithful := hfaith
      normal := hnormal
      finite := hfin
      projections := fun i => π (P i)
      isProjection := fun i => (hP i).map π
      moments := fun i j => by rw [←map_mul,hpres] }
  exact ⟨r,fun hA => (hdim hA).2⟩

theorem normal_model_cstar_moments {m : Moments ι} (r : NormalTracialRealization m) :
    ∃ (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
      (τ : A →ₚ[ℂ] ℂ) (P : ι → A),
      τ 1=1 ∧ (∀ a b, τ (a*b)=τ (b*a)) ∧ (∀ i, IsStarProjection (P i)) ∧
      (∀ i j, m i j=(τ (P i*P j)).re) ∧
      (FiniteDimensional ℂ r.algebra.toStarSubalgebra → FiniteDimensional ℂ A) := by
  let M := r.algebra
  have hpos (a : M.toStarSubalgebra) : 0≤r.trace (star a*a) := by
    apply r.trace.map_nonneg
    change 0≤star (a : r.Hilbert →L[ℂ] r.Hilbert)*(a : r.Hilbert →L[ℂ] r.Hilbert)
    exact star_mul_self_nonneg _
  let L := r.trace.toLinearMap
  letI : IsClosed (M.toStarSubalgebra : Set (r.Hilbert →L[ℂ] r.Hilbert)) := by
    change IsClosed (M : Set (r.Hilbert →L[ℂ] r.Hilbert))
    rw [←M.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  letI : PartialOrder M.toStarSubalgebra := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing M.toStarSubalgebra := CStarAlgebra.spectralOrderedRing _
  let σ := positiveLinearMapOfStarSquares L hpos
  exact ⟨M.toStarSubalgebra,inferInstance,inferInstance,inferInstance,σ,r.projections,
    r.normalized,r.cyclic,r.isProjection,r.moments,fun h => h⟩

theorem normal_tracial_moment_set_eq : normalTracialMomentSet ι=tracialMomentSet ι := by
  ext m
  constructor
  · rintro ⟨r⟩
    rcases normal_model_cstar_moments r with ⟨A,hA,hO,hS,τ,P,h1,htr,hP,ht,_⟩
    have he : m=(fun i j => (τ (P i*P j)).re) := funext fun i => funext (ht i)
    rw [he]
    exact cstar_moments_mem τ h1 htr P hP
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨r,_⟩ := cstar_normal_tracial_realization (gnsTrace f hf) (gnsTrace_one f hf)
      (gnsTrace_cyclic f hf) (gnsProjection f hf) (gnsProjection_isStarProjection f hf)
    rw [gnsTrace_moments f hf] at r
    exact ⟨r⟩

theorem finite_normal_tracial_moment_set_eq :
    finiteNormalTracialMomentSet ι={m : Moments ι | FiniteTracialRealizable m} := by
  ext m
  constructor
  · rintro ⟨r,hr⟩
    rcases normal_model_cstar_moments r with ⟨A,hA,hO,hS,τ,P,h1,htr,hP,ht,hd⟩
    exact ⟨A,hA,hO,hS,hd hr,τ,P,h1,htr,hP,ht⟩
  · rintro ⟨A,hA,hO,hS,hD,τ,P,h1,htr,hP,ht⟩
    have he : m=(fun i j => (τ (P i*P j)).re) := funext fun i => funext (ht i)
    rw [he]
    obtain ⟨r,hr⟩ := cstar_normal_tracial_realization τ h1 htr P hP
    exact ⟨r,hr hD⟩

theorem normal_tracial_moments_compact_convex :
    IsCompact (normalTracialMomentSet ι) ∧ Convex ℝ (normalTracialMomentSet ι) := by
  rw [normal_tracial_moment_set_eq]
  exact ⟨tracialMomentSet_isCompact,tracialMomentSet_convex⟩

theorem NormalTracialRealization.complex_moments {m : Moments ι}
    (r : NormalTracialRealization m) (i j : ι) :
    r.trace (r.projections i*r.projections j)=(m i j : ℂ) := by
  let P := r.projections i
  let Q := r.projections j
  have hP := r.isProjection i
  have hQ := r.isProjection j
  have hp : 0≤star (P*Q)*(P*Q) := by
    change 0≤star ((P*Q : r.algebra.toStarSubalgebra) : r.Hilbert →L[ℂ] r.Hilbert)*
      ((P*Q : r.algebra.toStarSubalgebra) : r.Hilbert →L[ℂ] r.Hilbert)
    exact star_mul_self_nonneg _
  have h := r.trace.map_nonneg hp
  have he : star (P*Q)*(P*Q)=Q*P*Q := by
    rw [star_mul,hP.isSelfAdjoint.star_eq,hQ.isSelfAdjoint.star_eq]
    calc
      (Q*P)*(P*Q)=Q*(P*P)*Q := by simp only [mul_assoc]
      _=Q*P*Q := by rw [hP.isIdempotentElem.eq]
  rw [he,r.cyclic (Q*P) Q,←mul_assoc,hQ.isIdempotentElem.eq,r.cyclic Q P] at h
  have him := (Complex.nonneg_iff.mp h).2
  rw [r.moments i j]
  apply Complex.ext <;> simp [P,Q] at him ⊢
  exact him.symm

end SynchronousBinary
