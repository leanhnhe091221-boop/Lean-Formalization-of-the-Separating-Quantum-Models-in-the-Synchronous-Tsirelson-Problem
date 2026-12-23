import SynchronousBinary.Shared.Analysis.PartialIsometryOrder
import SynchronousBinary.Shared.Traces.VonNeumannProjectionLimits
import Mathlib.Tactic.Linarith

/-! Increasing partial isometries are pointwise Cauchy because their increments
have the same Gram operators as the increments of their initial projections. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.VonNeumannOrder
open scoped ComplexOrder Topology
open Filter VonNeumannProjection
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma norm_apply_eq_of_gram_eq (A B : H →L[ℂ] H) (h : star A*A=star B*B) (x : H) :
    ‖A x‖=‖B x‖ := by
  have he : inner ℂ (A x) (A x)=inner ℂ (B x) (B x) := by
    rw [←A.adjoint_inner_left,←B.adjoint_inner_left]
    exact congrArg (fun T : H →L[ℂ] H => inner ℂ (T x) x) h
  simp only [inner_self_eq_norm_sq_to_K] at he
  have hr : ‖A x‖^2=‖B x‖^2 := by exact_mod_cast he
  nlinarith [norm_nonneg (A x),norm_nonneg (B x)]

namespace PartialIsometry
variable {M : VonNeumannAlgebra H}

lemma norm_le_one (V : PartialIsometry M) : ‖V.val‖≤1 := by
  have hn : ‖V.val‖*‖V.val‖≤1 := by
    rw [←CStarRing.norm_star_mul_self]
    exact IsStarProjection.norm_le V.initial V.initial_projection
  nlinarith [norm_nonneg V.val]

lemma norm_apply_initial (V : PartialIsometry M) (x : H) :
    ‖(V.val : H →L[ℂ] H) x‖=‖(V.initial : H →L[ℂ] H) x‖ := by
  apply norm_apply_eq_of_gram_eq
  exact congrArg Subtype.val (show star V.val*V.val=star V.initial*V.initial by
    rw [V.initial_projection.isSelfAdjoint.star_eq,V.initial_projection.isIdempotentElem.eq]; rfl)

lemma extension_distance {V W : PartialIsometry M} (h : V≤W) (x : H) :
    dist ((W.val : H →L[ℂ] H) x) ((V.val : H →L[ℂ] H) x)=
      dist ((W.initial : H →L[ℂ] H) x) ((V.initial : H →L[ℂ] H) x) := by
  rw [dist_eq_norm,dist_eq_norm]
  apply norm_apply_eq_of_gram_eq
    (((W.val-V.val : M.toStarSubalgebra) : H →L[ℂ] H))
    (((W.initial-V.initial : M.toStarSubalgebra) : H →L[ℂ] H))
  exact congrArg Subtype.val (show star (W.val-V.val)*(W.val-V.val)=
      star (W.initial-V.initial)*(W.initial-V.initial) by
    rw [difference_gram h,(difference_projection h).isSelfAdjoint.star_eq,
      (difference_projection h).isIdempotentElem.eq])

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]

theorem initial_strong_limit (V : ι → PartialIsometry M) (hm : Monotone V) :
    ∃ P : Projection M, (∀ i, (V i).initial≤P.val) ∧
      (∀ Q : Projection M, (∀ i, (V i).initial≤Q.val) → P≤Q) ∧
      ∀ x, Tendsto (fun i => ((V i).initial : H →L[ℂ] H) x) atTop
        (𝓝 ((P.val : H →L[ℂ] H) x)) := by
  let A : ι → Projection M := fun i => ⟨(V i).initial,(V i).initial_projection⟩
  let s := Set.range A
  let f : ι → s := fun i => ⟨A i,⟨i,rfl⟩⟩
  have hf : Tendsto f atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro P
    obtain ⟨i,hi⟩ := P.property
    refine ⟨i,fun j hj => ?_⟩
    change P.val≤A j
    rw [←hi]
    exact initial_mono (hm hj)
  refine ⟨join M s,fun i => le_join M s (A i) ⟨i,rfl⟩,?_,?_⟩
  · intro Q hQ
    exact join_le M s Q (fun _ ⟨i,hi⟩ => hi ▸ hQ i)
  · intro x
    have hh := (join_strong_limit M s x).comp hf
    simpa only [Function.comp_def,f,A] using hh

theorem monotone_pointwise_cauchy (V : ι → PartialIsometry M) (hm : Monotone V) (x : H) :
    Cauchy (Filter.map (fun i => ((V i).val : H →L[ℂ] H) x) atTop) := by
  obtain ⟨P,_,_,hlim⟩ := initial_strong_limit V hm
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,?_⟩
  intro ε hε
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.mp
    ((hlim x).eventually (Metric.ball_mem_nhds _ (show 0<ε/4 by linarith)))
  have hnear (j : ι) (hj : i₀≤j) : dist (((V j).val : H →L[ℂ] H) x) (((V i₀).val : H →L[ℂ] H) x)<ε/2 := by
    rw [extension_distance (hm hj)]
    have hi : dist (((V i₀).initial : H →L[ℂ] H) x) ((P.val : H →L[ℂ] H) x)<ε/4 := hi₀ i₀ le_rfl
    have hj' : dist (((V j).initial : H →L[ℂ] H) x) ((P.val : H →L[ℂ] H) x)<ε/4 := hi₀ j hj
    have hd := dist_triangle (((V j).initial : H →L[ℂ] H) x) ((P.val : H →L[ℂ] H) x) (((V i₀).initial : H →L[ℂ] H) x)
    rw [dist_comm ((P.val : H →L[ℂ] H) x)] at hd
    linarith
  refine ⟨(fun i => ((V i).val : H →L[ℂ] H) x) '' Set.Ici i₀,?_,?_⟩
  · exact Filter.mem_map.mpr (eventually_atTop.mpr ⟨i₀,fun j hj => ⟨j,hj,rfl⟩⟩)
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    have hd := dist_triangle (((V i).val : H →L[ℂ] H) x) (((V i₀).val : H →L[ℂ] H) x) (((V j).val : H →L[ℂ] H) x)
    have hj' := hnear j hj
    rw [dist_comm (((V j).val : H →L[ℂ] H) x)] at hj'
    linarith [hnear i hi]

end PartialIsometry
end SynchronousBinary.VonNeumannOrder
