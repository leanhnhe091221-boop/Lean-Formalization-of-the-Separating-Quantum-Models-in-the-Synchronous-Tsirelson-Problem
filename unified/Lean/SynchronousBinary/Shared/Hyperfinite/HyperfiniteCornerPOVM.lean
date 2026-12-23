import SynchronousBinary.Shared.Hyperfinite.HyperfiniteNormalFactor
import SynchronousBinary.Matrix.Ultraproducts.MatrixUltraproductCornerPOVM
import SynchronousBinary.Eight.Clocks.ClockCommonNegativePart

/-! Actual finite tuples in R^omega come from a trace-preserving matrix
ultraproduct embedding; this transfers normalized corner POVM approximation. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace SynchronousBinary.Hyperfinite
open MatrixAnalysis Filter
open scoped ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator

def stageNormalMap (s : ℕ → ℕ) :
    MatrixFiniteOperatorAlgebra (fun k => HyperfiniteConstruction.dims (s k))
      (fun k => HyperfiniteConstruction.dims_pos (s k)) (hyperfilter ℕ) →⋆ₐ[ℂ]
        ultrapowerAlgebra.toStarSubalgebra :=
  ultrapowerEquiv.toStarAlgHom.comp ((stageQuotientMap s).comp
    (matrixFiniteEquiv _ (fun k => HyperfiniteConstruction.dims_pos (s k))
      (hyperfilter ℕ) Nat.hyperfilter_le_atTop).symm.toStarAlgHom)

theorem stageNormalMap_injective (s : ℕ → ℕ) : Function.Injective (stageNormalMap s) :=
  ultrapowerEquiv.injective.comp ((stageQuotientMap_injective s).comp
    (matrixFiniteEquiv _ (fun k => HyperfiniteConstruction.dims_pos (s k))
      (hyperfilter ℕ) Nat.hyperfilter_le_atTop).symm.injective)

theorem stageNormalMap_trace (s : ℕ → ℕ)
    (a : MatrixFiniteOperatorAlgebra (fun k => HyperfiniteConstruction.dims (s k))
      (fun k => HyperfiniteConstruction.dims_pos (s k)) (hyperfilter ℕ)) :
    ultrapowerNormalTrace (stageNormalMap s a)=matrixFiniteTrace _
      (fun k => HyperfiniteConstruction.dims_pos (s k)) (hyperfilter ℕ) a := by
  let F := matrixFiniteEquiv _ (fun k => HyperfiniteConstruction.dims_pos (s k))
    (hyperfilter ℕ) Nat.hyperfilter_le_atTop
  exact (ultrapowerEquiv_trace (stageQuotientMap s (F.symm a))).trans
    ((stageQuotientMap_trace s (F.symm a)).trans
      ((matrixFiniteEquiv_trace _ (fun k => HyperfiniteConstruction.dims_pos (s k))
        (hyperfilter ℕ) Nat.hyperfilter_le_atTop (F.symm a)).symm.trans
        (congrArg (matrixFiniteTrace _ (fun k => HyperfiniteConstruction.dims_pos (s k))
          (hyperfilter ℕ)) (F.apply_symm_apply a))))

theorem finite_tuple_stage_normal_preimage {I : Type*} [Fintype I]
    (x : I → ultrapowerAlgebra.toStarSubalgebra) :
    ∃ (s : ℕ → ℕ) (y : I → MatrixFiniteOperatorAlgebra
      (fun k => HyperfiniteConstruction.dims (s k))
      (fun k => HyperfiniteConstruction.dims_pos (s k)) (hyperfilter ℕ)),
      ∀ i, stageNormalMap s (y i)=x i := by
  classical
  choose B hB using fun i => TracialUltrapower.quotientMk_surjective trace trace_cyclic
    (hyperfilter ℕ : Filter ℕ) (ultrapowerEquiv.symm (x i))
  obtain ⟨s,A,hA⟩ := sequence_stage_approximation B
  let F := matrixFiniteEquiv _ (fun k => HyperfiniteConstruction.dims_pos (s k))
    (hyperfilter ℕ) Nat.hyperfilter_le_atTop
  refine ⟨s,fun i => F (matrixQuotientMk _ _ (A i)),fun i => ?_⟩
  change ultrapowerEquiv (stageQuotientMap s (F.symm (F (matrixQuotientMk _ _ (A i)))))=_
  have he := congrArg (fun z => ultrapowerEquiv (stageQuotientMap s z))
    (F.symm_apply_apply (matrixQuotientMk _ _ (A i)))
  exact he.trans ((congrArg ultrapowerEquiv ((hA i).trans (hB i))).trans
    (ultrapowerEquiv.apply_symm_apply (x i)))

theorem matrix_embedding_corner_povm {A I : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype I] [Nonempty I]
    (dims : ℕ → ℕ) (hd : ∀ n, 0<dims n) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (τ : A →ₚ[ℂ] ℂ) (j : MatrixFiniteOperatorAlgebra dims hd U →⋆ₐ[ℂ] A)
    (hj : Function.Injective j) (htrace : ∀ a, τ (j a)=matrixFiniteTrace dims hd U a)
    (E : MatrixFiniteOperatorAlgebra dims hd U) (T : I → MatrixFiniteOperatorAlgebra dims hd U)
    (hE : IsStarProjection (j E)) (hne : j E≠0)
    (hT : ∀ i, 0≤j (T i)) (hs : ∑ i, j (T i)=j E)
    (hET : ∀ i, j E*j (T i)*j E=j (T i)) :
    MatrixPOVMApproximable (fun i l => (τ (j (T i)*j (T l))).re/(τ (j E)).re) := by
  have hp : IsStarProjection E := by
    constructor
    · apply hj
      exact (map_mul j E E).trans hE.isIdempotentElem.eq
    · apply hj
      exact (map_star j E).trans hE.isSelfAdjoint.star_eq
  have hne' : E≠0 := by intro h;apply hne;simpa only [h,map_zero]
  have hpos (i : I) : 0≤T i := injective_starHom_nonneg j hj (T i) (hT i)
  have hsum : ∑ i, T i=E := by apply hj;simpa only [map_sum] using hs
  have hcorner (i : I) : E*T i*E=T i := by
    apply hj
    simpa only [map_mul] using hET i
  have h := matrixFinite_corner_povm_moments_approximable dims hd U hU E hp hne' T hpos hsum hcorner
  simpa only [← map_mul j,htrace] using h

theorem corner_povm_of_finite_matrix_covers {A I : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype I]
    (τ : A →ₚ[ℂ] ℂ)
    (hpre : ∀ x : Option I → A, ∃ (dims : ℕ → ℕ) (hd : ∀ n, 0<dims n)
      (j : MatrixFiniteOperatorAlgebra dims hd (hyperfilter ℕ) →⋆ₐ[ℂ] A),
      Function.Injective j ∧ (∀ a, τ (j a)=matrixFiniteTrace dims hd (hyperfilter ℕ) a) ∧
      ∃ Y : Option I → MatrixFiniteOperatorAlgebra dims hd (hyperfilter ℕ), ∀ i, j (Y i)=x i)
    (E : A) (hE : IsStarProjection E) (hne : E≠0) (T : I → A) (hT : ∀ i, 0≤T i)
    (hs : ∑ i, T i=E) (hET : ∀ i, E*T i*E=T i) :
    MatrixPOVMApproximable (fun i l => (τ (T i*T l)).re/(τ E).re) := by
  classical
  haveI : Nonempty I := by
    obtain ⟨i,_⟩ := Finset.nonempty_of_sum_ne_zero (fun h => hne (hs.symm.trans h))
    exact ⟨i⟩
  obtain ⟨dims,hd,j,hj,htrace,Y,hY⟩ := hpre (Option.elim · E T)
  have hEn : j (Y none)=E := hY none
  have hTi (i : I) : j (Y (some i))=T i := hY (some i)
  have h := matrix_embedding_corner_povm dims hd (hyperfilter ℕ) Nat.hyperfilter_le_atTop
    τ j hj htrace (Y none) (fun i => Y (some i))
    (hEn.symm ▸ hE) (hEn.symm ▸ hne) (fun i => (hTi i).symm ▸ hT i)
    (by simpa only [hTi,hEn] using hs) (fun i => by simpa only [hTi,hEn] using hET i)
  simpa only [hTi,hEn] using h

theorem normal_ultrapower_corner_povm_approximable {I : Type*} [Fintype I]
    (E : ultrapowerAlgebra.toStarSubalgebra) (hE : IsStarProjection E) (hne : E≠0)
    (T : I → ultrapowerAlgebra.toStarSubalgebra) (hT : ∀ i, 0≤T i)
    (hs : ∑ i, T i=E) (hET : ∀ i, E*T i*E=T i) :
    MatrixPOVMApproximable (fun i j =>
      (ultrapowerNormalTrace (T i*T j)).re/(ultrapowerNormalTrace E).re) := by
  apply corner_povm_of_finite_matrix_covers ultrapowerNormalTrace _ E hE hne T hT hs hET
  intro x
  exact (finite_tuple_stage_normal_preimage x).elim (fun s h => h.elim (fun Y hY =>
    ⟨_,fun k => HyperfiniteConstruction.dims_pos (s k),stageNormalMap s,
      stageNormalMap_injective s,stageNormalMap_trace s,Y,hY⟩))


theorem povm_approximable_complex_sequence {I : Type*} [Fintype I]
    (m : Moments I) (hm : MatrixPOVMApproximable m) :
    ∃ (dims : ℕ → ℕ), (∀ n, 0<dims n) ∧
      ∃ P : (n : ℕ) → I → CMatrix (dims n), (∀ n i, 0≤P n i) ∧
        (∀ n, ∑ i, P n i=1) ∧
        ∀ i j, Tendsto (fun n => normalizedTrace (P n i*P n j)) atTop (𝓝 (m i j : ℂ)) := by
  classical
  have hex (n : ℕ) : ∃ (d : ℕ), 0<d ∧ ∃ P : I → CMatrix d,
      (∀ i, 0≤P i) ∧ (∑ i, P i=1) ∧
      ∀ i j, |m i j-matrixMoments P i j|<1/((n:ℝ)+1) := by
    obtain ⟨m',hm',he⟩ := matrixPOVMApproximable_iff.mp hm (1/((n:ℝ)+1)) (by positivity)
    obtain ⟨d,hd,P,hP,hs,rfl⟩ := hm'
    exact ⟨d,hd,P,hP,hs,he⟩
  choose dims hd P hP hs he using hex
  refine ⟨dims,hd,P,hP,hs,fun i j => ?_⟩
  have ht : Tendsto (fun n => matrixMoments (P n) i j) atTop (𝓝 (m i j)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨n,hn⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
    refine ⟨n,fun k hk => ?_⟩
    rw [Real.dist_eq,abs_sub_comm]
    exact (he k i j).trans (hn k hk)
  have hc (n : ℕ) : normalizedTrace (P n i*P n j)=(matrixMoments (P n) i j : ℂ) := by
    have hi := (Complex.nonneg_iff.mp (matrix_positive_trace_product (hP n i) (hP n j))).2.symm
    apply Complex.ext
    · simp [normalizedTrace,matrixMoments,Complex.div_natCast_re]
    · simp [normalizedTrace,Complex.div_natCast_im,hi]
  simpa only [hc,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ht

theorem positive_corner_moment_complex {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (E a b : A) (hE : 0≤E) (ha : 0≤a) (hb : 0≤b) :
    (((τ (a*b)).re/(τ E).re : ℝ) : ℂ)=τ (a*b)/τ E := by
  have hx : ((τ (a*b)).re : ℂ)=τ (a*b) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp (ProjectionDifference.trace_positive_product τ htr a b ha hb)).2
  have hy : ((τ E).re : ℂ)=τ E := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp (τ.map_nonneg hE)).2
  rw [Complex.ofReal_div,hx,hy]

theorem normal_ultrapower_corner_povm_sequence {I : Type*} [Fintype I]
    (E : ultrapowerAlgebra.toStarSubalgebra) (hE : IsStarProjection E) (hne : E≠0)
    (T : I → ultrapowerAlgebra.toStarSubalgebra) (hT : ∀ i, 0≤T i)
    (hs : ∑ i, T i=E) (hET : ∀ i, E*T i*E=T i) :
    ∃ (dims : ℕ → ℕ), (∀ n, 0<dims n) ∧
      ∃ P : (n : ℕ) → I → CMatrix (dims n), (∀ n i, 0≤P n i) ∧
        (∀ n, ∑ i, P n i=1) ∧
        ∀ i j, Tendsto (fun n => normalizedTrace (P n i*P n j)) atTop
          (𝓝 (ultrapowerNormalTrace (T i*T j)/ultrapowerNormalTrace E)) := by
  have hc := povm_approximable_complex_sequence _
    (normal_ultrapower_corner_povm_approximable E hE hne T hT hs hET)
  have he (i j : I) := positive_corner_moment_complex ultrapowerNormalTrace
    ultrapowerNormalTrace_cyclic
    E (T i) (T j) hE.nonneg (hT i) (hT j)
  simpa only [he] using hc

end SynchronousBinary.Hyperfinite
