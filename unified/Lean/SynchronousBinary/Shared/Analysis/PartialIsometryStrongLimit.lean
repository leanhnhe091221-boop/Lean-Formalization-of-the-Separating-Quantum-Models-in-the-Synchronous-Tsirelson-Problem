import SynchronousBinary.Shared.Analysis.PartialIsometryStrongBounds
import SynchronousBinary.Shared.Traces.VonNeumannPositiveLimits
import SynchronousBinary.Shared.Analysis.OperatorRangeIsometry

/-! Directed extension families of partial isometries have a strong limit in the
original von Neumann algebra, preserving initial and final corner bounds. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.VonNeumannOrder.PartialIsometry
open scoped ComplexOrder Topology
open Filter VonNeumannProjection OperatorSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}
variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]

theorem monotone_strong_limit (V : ι → PartialIsometry M) (hm : Monotone V) :
    ∃ W : PartialIsometry M,
      (∀ x, Tendsto (fun i => ((V i).val : H →L[ℂ] H) x) atTop (𝓝 ((W.val : H →L[ℂ] H) x))) ∧
      (∀ i, V i≤W) ∧
      (∀ Q : Projection M, (∀ i, (V i).initial≤Q.val) → W.initial≤Q.val) ∧
      (∀ Q : Projection M, (∀ i, (V i).final≤Q.val) → W.final≤Q.val) := by
  obtain ⟨P,hiP,hleast,hPlim⟩ := initial_strong_limit V hm
  obtain ⟨S,hSlim⟩ : ∃ S : H →L[ℂ] H,
      ∀ x, Tendsto (fun i => ((V i).val : H →L[ℂ] H) x) atTop (𝓝 (S x)) := by
    choose f hf using fun x => cauchy_map_iff_exists_tendsto.mp (monotone_pointwise_cauchy V hm x)
    have hb : Bornology.IsBounded (Set.range (fun i => ((V i).val : H →L[ℂ] H))) :=
      (isBounded_iff_forall_norm_le).mpr ⟨1,fun _ ⟨i,hi⟩ => hi ▸ (V i).norm_le_one⟩
    exact ⟨ContinuousLinearMap.ofTendstoOfBoundedRange f (fun i => ((V i).val : H →L[ℂ] H))
      (tendsto_pi_nhds.mpr hf) hb,hf⟩
  have hmem := mem_of_strong_limit M (fun i => ((V i).val : H →L[ℂ] H))
    (fun i => (V i).val.property) S hSlim
  have hnorm (x : H) : ‖S x‖=‖(P.val : H →L[ℂ] H) x‖ := by
    have hv := (hSlim x).norm
    have hp := (hPlim x).norm
    have he : (fun i => ‖((V i).val : H →L[ℂ] H) x‖)=(fun i => ‖((V i).initial : H →L[ℂ] H) x‖) :=
      funext (fun i => (V i).norm_apply_initial x)
    rw [he] at hv
    exact tendsto_nhds_unique hv hp
  obtain ⟨R,hRP,hRi,_,hRs⟩ := range_partial_isometry (P.val : H →L[ℂ] H) S hnorm
  have hPs : IsStarProjection (P.val : H →L[ℂ] H) := P.property.map M.toStarSubalgebra.subtype
  have hsupport : leftSupport (P.val : H →L[ℂ] H)=(P.val : H →L[ℂ] H) := leftSupport_projection _ hPs
  rw [hsupport] at hRi hRs
  have hSR : S=R := hRP.symm.trans hRs
  have hSS : star S*S=(P.val : H →L[ℂ] H) := by rw [hSR]; exact hRi
  have hSP : S*(P.val : H →L[ℂ] H)=S := by rw [hSR]; exact hRs
  let W : PartialIsometry M := ⟨⟨S,hmem⟩,by
    apply Subtype.ext
    change S*(star S*S)=S
    rw [hSS,hSP]⟩
  have hWi : W.initial=P.val := Subtype.ext hSS
  have hSi (i : ι) : W.val*(V i).initial=(V i).val := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    have he : ∀ᶠ j in atTop, ((V j).val : H →L[ℂ] H) (((V i).initial : H →L[ℂ] H) x)=((V i).val : H →L[ℂ] H) x :=
      eventually_atTop.mpr ⟨i,fun j hij =>
        congrArg (fun T : M.toStarSubalgebra => (T : H →L[ℂ] H) x) (extension (hm hij))⟩
    exact tendsto_nhds_unique (hSlim (((V i).initial : H →L[ℂ] H) x))
      (tendsto_const_nhds.congr' (Filter.Eventually.mono he (fun _ hj => hj.symm)))
  refine ⟨W,hSlim,fun i => ⟨hWi.symm ▸ hiP i,hSi i⟩,?_,?_⟩
  · intro Q hQ
    rw [hWi]
    exact hleast Q hQ
  · intro Q hQ
    have hQV (i : ι) : Q.val*(V i).val=(V i).val := by
      have hQf := ((V i).final_projection.le_iff_mul_eq_right Q.property).mp (hQ i)
      have hfv : (V i).final*(V i).val=(V i).val := by
        change ((V i).val*star (V i).val)*(V i).val=(V i).val
        rw [mul_assoc,(V i).triple]
      calc
        _=Q.val*((V i).final*(V i).val) := by rw [hfv]
        _=(V i).val := by rw [←mul_assoc,hQf,hfv]
    have hQS : Q.val*W.val=W.val := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro x
      have hlim := (Q.val : H →L[ℂ] H).continuous.continuousAt.tendsto.comp (hSlim x)
      have he : (fun i => (Q.val : H →L[ℂ] H) (((V i).val : H →L[ℂ] H) x))=(fun i => ((V i).val : H →L[ℂ] H) x) :=
        funext (fun i => congrArg (fun T : M.toStarSubalgebra => (T : H →L[ℂ] H) x) (hQV i))
      change Tendsto (fun i => (Q.val : H →L[ℂ] H) (((V i).val : H →L[ℂ] H) x)) atTop (𝓝 ((Q.val : H →L[ℂ] H) (S x))) at hlim
      rw [he] at hlim
      exact tendsto_nhds_unique hlim (hSlim x)
    apply (W.final_projection.le_iff_mul_eq_right Q.property).mpr
    change Q.val*(W.val*star W.val)=W.val*star W.val
    rw [←mul_assoc,hQS]

end SynchronousBinary.VonNeumannOrder.PartialIsometry
