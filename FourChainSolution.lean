import SynchronousBinary

/-! Proofs of the independent four-projection supporting interfaces. -/
noncomputable section
namespace FourChainChecks

theorem quotient_word_growth {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (x y z t : A) (hx : x*x=0) (hy : y*y=0) (hz : z*z=0) (ht : t*t=0)
    (hs : x+y+z+t=0) (n : ℕ) :
    Module.finrank K (Submodule.span K {a : A | ∃ w : List (Fin 4),
      w.length ≤ n ∧ a = (w.map (![x,y,z,t])).prod}) ≤ 8*(n+1)^2 :=
  SynchronousBinary.FourWordSpan.four_wordSpace_finrank_le x y z t hx hy hz ht hs n

theorem generic_relation_rank {L σ m n : Type*} [Field L] [Algebra ℚ L]
    [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n (MvPolynomial σ ℚ)) (c : σ → L)
    (hc : AlgebraicIndependent ℚ c) (v : σ → ℚ) :
    (M.map (MvPolynomial.eval v)).rank ≤ (M.map (MvPolynomial.aeval c)).rank :=
  SynchronousBinary.FourSpecialization.rational_rank_le_generic M c hc v

theorem unitary_stationarity {A : Type*} [CStarAlgebra A]
    (τ : A →L[ℝ] ℝ) (htr : ∀ a b : A, τ (a*b) = τ (b*a))
    (hfaith : ∀ a : A, τ (star a*a)=0 → a=0)
    (P K : A) (hP : IsSelfAdjoint P) (hK : IsSelfAdjoint K)
    (hmax : ∀ u : unitary A, τ ((u : A)*P*star (u : A)*K) ≤ τ (P*K)) :
    Commute P K :=
  SynchronousBinary.FourStationarity.commute_of_unitary_maximum τ htr hfaith P K hP hK hmax

theorem graded_dimension {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (P : Fin 4 → A) (hP : ∀ i, P i*P i=P i) (c : Fin 4 → Fin 4 → K)
    (hc : ∀ i, Commute (P i) (∑ j, c i j • P j)) (k : ℕ) :
    Module.finrank K (SynchronousBinary.FourGraded.newDirections (K := K) P k) ≤
      Module.finrank K (SynchronousBinary.FourGraded.DegreeQuotient c (k+1)) :=
  SynchronousBinary.FourGraded.associated_graded_dimension_le P hP c hc k

theorem filtered_dimension {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (P : Fin 4 → A) (hP : ∀ i, P i*P i=P i) (c : Fin 4 → Fin 4 → K)
    (hc : ∀ i, Commute (P i) (∑ j, c i j • P j)) (n : ℕ) :
    Module.finrank K (SynchronousBinary.FourWordSpan.wordSpace (K := K) P n) ≤
      1 + ∑ j ∈ Finset.range n,
        Module.finrank K (SynchronousBinary.FourGraded.DegreeQuotient c (j+1)) :=
  SynchronousBinary.FourGraded.filtered_dimension_le P hP c hc n

theorem relation_matrix_dimension {K : Type*} [Field K]
    (c : Fin 4 → Fin 4 → K) (d : ℕ) :
    Module.finrank K (SynchronousBinary.FourGraded.DegreeQuotient c (d+2)) =
      4^(d+2) - (SynchronousBinary.FourGraded.relationMatrix c d).rank :=
  SynchronousBinary.FourGraded.degreeQuotient_finrank c d

theorem relation_specialization {L σ : Type*} [Field L] [Algebra ℚ L]
    (c : Fin 4 → Fin 4 → MvPolynomial σ ℚ) (a : σ → L)
    (ha : AlgebraicIndependent ℚ a) (v : σ → ℚ) (k : ℕ) :
    Module.finrank L (SynchronousBinary.FourGraded.DegreeQuotient
      (fun i j => MvPolynomial.aeval a (c i j)) k) ≤
    Module.finrank ℚ (SynchronousBinary.FourGraded.DegreeQuotient
      (fun i j => MvPolynomial.eval v (c i j)) k) :=
  SynchronousBinary.FourGraded.degreeQuotient_specialization c a ha v k

theorem stationary_filtration_specialization {L A σ : Type*}
    [Field L] [Ring A] [Algebra L A] [Algebra ℚ L]
    (P : Fin 4 → A) (hP : ∀ i, P i*P i=P i)
    (c : Fin 4 → Fin 4 → MvPolynomial σ ℚ) (a : σ → L)
    (ha : AlgebraicIndependent ℚ a)
    (hc : ∀ i, Commute (P i) (∑ j, MvPolynomial.aeval a (c i j) • P j))
    (v : σ → ℚ) (n : ℕ) :
    Module.finrank L (SynchronousBinary.FourWordSpan.wordSpace (K := L) P n) ≤
      1 + ∑ j ∈ Finset.range n,
        Module.finrank ℚ (SynchronousBinary.FourGraded.DegreeQuotient
          (fun i j => MvPolynomial.eval v (c i j)) (j+1)) :=
  SynchronousBinary.FourGraded.stationary_filtration_specialization P hP c a ha hc v n

theorem equal_weight_growth {K : Type*} [Field K] (k : ℕ) :
    Module.finrank K (SynchronousBinary.FourGraded.DegreeQuotient
      (fun _ _ : Fin 4 => (1 : K)) k) ≤ 8*(k+1)^3 :=
  SynchronousBinary.FourGraded.equalWeight_degree_polynomial_bound k

theorem generic_stationary_polynomial_growth {L A : Type*}
    [Field L] [Ring A] [Algebra L A] [Algebra ℚ L]
    (P : Fin 4 → A) (hP : ∀ i, P i*P i=P i)
    (a : Fin 6 → L) (ha : AlgebraicIndependent ℚ a)
    (hc : ∀ i, Commute (P i) (∑ j,
      MvPolynomial.aeval a (SynchronousBinary.FourGraded.sixCoefficients i j) • P j))
    (n : ℕ) :
    Module.finrank L (SynchronousBinary.FourWordSpan.wordSpace (K := L) P n) ≤ 8*(n+1)^4 :=
  SynchronousBinary.FourGraded.generic_stationary_polynomial_growth P hP a ha hc n

theorem generic_stationary_subexponential_growth {L A : Type*}
    [Field L] [Ring A] [Nontrivial A] [Algebra L A] [Algebra ℚ L]
    (P : Fin 4 → A) (hP : ∀ i, P i*P i=P i)
    (a : Fin 6 → L) (ha : AlgebraicIndependent ℚ a)
    (hc : ∀ i, Commute (P i) (∑ j,
      MvPolynomial.aeval a (SynchronousBinary.FourGraded.sixCoefficients i j) • P j)) :
    Filter.Tendsto (fun n : ℕ =>
      (Module.finrank L (SynchronousBinary.FourWordSpan.wordSpace (K := L) P n) : ℝ)^((1 : ℝ)/n))
      Filter.atTop (nhds 1) :=
  SynchronousBinary.FourGraded.generic_stationary_subexponential_growth P hP a ha hc

theorem generic_unitary_maximum_subexponential_growth {A : Type*}
    [CStarAlgebra A] [Nontrivial A]
    (τ : A →L[ℝ] ℝ) (htr : ∀ x y : A, τ (x*y)=τ (y*x))
    (hfaith : ∀ x : A, τ (star x*x)=0 → x=0)
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i))
    (a : Fin 6 → ℝ) (ha : AlgebraicIndependent ℚ a)
    (hmax : ∀ i (u : unitary A),
      τ ((u : A)*P i*star (u : A)*(∑ j, SynchronousBinary.FourGraded.sixWeights a i j • P j)) ≤
        τ (P i*(∑ j, SynchronousBinary.FourGraded.sixWeights a i j • P j))) :
    Filter.Tendsto (fun n : ℕ =>
      (Module.finrank ℂ (SynchronousBinary.FourWordSpan.wordSpace (K := ℂ) P n) : ℝ)^((1 : ℝ)/n))
      Filter.atTop (nhds 1) :=
  SynchronousBinary.FourGraded.generic_unitary_maximum_subexponential_growth τ htr hfaith P hP a ha hmax

theorem exists_generic_weights_in_open {U : Set (Fin 6 → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ a ∈ U, AlgebraicIndependent ℚ a :=
  SynchronousBinary.FourGraded.exists_generic_weights_in_open hU hne

theorem exists_generic_separated_maximum (S D : Set (SynchronousBinary.Moments (Fin 4)))
    (hS : IsCompact S) (m₀ : SynchronousBinary.Moments (Fin 4)) (hm₀ : m₀ ∈ S)
    (h₀ : ∀ e, |SynchronousBinary.FourGraded.edgeMoments m₀ e| ≤ 1)
    (hD : ∀ m ∈ D, ∀ e, |SynchronousBinary.FourGraded.edgeMoments m e| ≤ 1)
    (b : Fin 4 → ℝ) (c : Fin 6 → ℝ) (δ : ℝ) (hδ : 0<δ)
    (hsep : ∀ m ∈ D, SynchronousBinary.FourGraded.fourObjective b c m+δ ≤ SynchronousBinary.FourGraded.fourObjective b c m₀) :
    ∃ (a : Fin 6 → ℝ) (m : SynchronousBinary.Moments (Fin 4)),
      AlgebraicIndependent ℚ a ∧ m ∈ S ∧ m ∉ D ∧
      IsMaxOn (SynchronousBinary.FourGraded.fourObjective b a) S m ∧
      ∀ d ∈ D, SynchronousBinary.FourGraded.fourObjective b a d < SynchronousBinary.FourGraded.fourObjective b a m :=
  SynchronousBinary.FourGraded.exists_generic_separated_maximum S D hS m₀ hm₀ h₀ hD b c δ hδ hsep

open scoped ComplexOrder in
theorem cstar_objective_maximum_subexponential_growth {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1)
    (htr : ∀ x y : A, τ (x*y)=τ (y*x))
    (hfaith : ∀ x : A, τ (star x*x)=0 → x=0)
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i))
    (b : Fin 4 → ℝ) (a : Fin 6 → ℝ) (ha : AlgebraicIndependent ℚ a)
    (hmax : ∀ Q : Fin 4 → A, (∀ j, IsStarProjection (Q j)) →
      SynchronousBinary.FourGraded.fourObjective b a (fun j k => (τ (Q j*Q k)).re) ≤
        SynchronousBinary.FourGraded.fourObjective b a (fun j k => (τ (P j*P k)).re)) :
    Filter.Tendsto (fun n : ℕ =>
      (Module.finrank ℂ (SynchronousBinary.FourWordSpan.wordSpace (K := ℂ) P n) : ℝ)^((1 : ℝ)/n))
      Filter.atTop (nhds 1) :=
  SynchronousBinary.FourGraded.cstar_objective_maximum_subexponential_growth τ hτ htr hfaith P hP b a ha hmax

theorem matrix_moment_closure {ι : Type*} [Fintype ι] (m : SynchronousBinary.Moments ι) :
    SynchronousBinary.MatrixApproximable m ↔
      m ∈ closure {m : SynchronousBinary.Moments ι | SynchronousBinary.MatrixRealizable m} :=
  SynchronousBinary.matrixApproximable_iff_mem_closure m

theorem matrix_moment_compact {ι : Type*} [Fintype ι] :
    IsCompact {m : SynchronousBinary.Moments ι | SynchronousBinary.MatrixApproximable m} :=
  SynchronousBinary.matrixApproximable_isCompact

theorem matrix_moment_convex {ι : Type*} [Fintype ι] :
    Convex ℝ {m : SynchronousBinary.Moments ι | SynchronousBinary.MatrixApproximable m} :=
  SynchronousBinary.matrixApproximable_convex

theorem exists_generic_matrix_separator (m₀ : SynchronousBinary.Moments (Fin 4))
    (h₀ : SynchronousBinary.Admissible m₀) (hnot : ¬ SynchronousBinary.MatrixApproximable m₀) :
    ∃ (b : Fin 4 → ℝ) (a : Fin 6 → ℝ), AlgebraicIndependent ℚ a ∧
      ∀ m : SynchronousBinary.Moments (Fin 4), SynchronousBinary.MatrixApproximable m →
        SynchronousBinary.FourGraded.fourObjective b a m < SynchronousBinary.FourGraded.fourObjective b a m₀ :=
  SynchronousBinary.FourGraded.exists_generic_matrix_separator m₀ h₀ hnot

open scoped ComplexOrder in
theorem tracial_word_compact {ι : Type*} :
    IsCompact {f : List ι → ℂ | SynchronousBinary.TracialWords.IsTracialWordState f} :=
  SynchronousBinary.TracialWords.wordState_isCompact

open scoped ComplexOrder in
theorem faithful_tracial_realization {ι : Type*} (f : List ι → ℂ)
    (hf : SynchronousBinary.TracialWords.IsTracialWordState f) :
    Nonempty (SynchronousBinary.TracialWords.FaithfulTracialRealization f) :=
  SynchronousBinary.TracialWords.exists_faithful_realization f hf

open scoped ComplexOrder in
theorem faithful_tracial_moments_compact {ι : Type*} :
    IsCompact {m : SynchronousBinary.Moments ι |
      ∃ (f : List ι → ℂ) (r : SynchronousBinary.TracialWords.FaithfulTracialRealization f),
        (fun i j => (r.trace (r.projections i*r.projections j)).re) = m} :=
  SynchronousBinary.TracialWords.faithful_tracial_moments_isCompact

open scoped ComplexOrder in
theorem counterexample_subexponential_realization {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (htr : ∀ x y, τ (x*y)=τ (y*x))
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i))
    (hnot : ¬ SynchronousBinary.MatrixApproximable (fun i j => (τ (P i*P j)).re)) :
    ∃ (f : List (Fin 4) → ℂ) (r : SynchronousBinary.TracialWords.FaithfulTracialRealization f),
      ¬ SynchronousBinary.MatrixApproximable
        (fun i j => (r.trace (r.projections i*r.projections j)).re) ∧
      Filter.Tendsto (fun n : ℕ =>
        (Module.finrank ℂ (SynchronousBinary.FourWordSpan.wordSpace (K := ℂ) r.projections n) : ℝ)^
          ((1 : ℝ)/n)) Filter.atTop (nhds 1) :=
  SynchronousBinary.FourGraded.counterexample_has_subexponential_realization τ hτ htr P hP hnot

theorem finite_dimensional_unit_coordinates {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E,
      (∀ i, ‖b i‖ ≤ 1) ∧ ∀ i x, ‖b.repr x i‖ ≤ ‖x‖ :=
  SynchronousBinary.GrowthAnalysis.exists_unit_basis_coordinates

theorem cstar_tensor_dimension_bound {I A B C H K : Type*} [Fintype I]
    [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π)
    (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (hρ : Function.Injective ρ)
    (α : A →⋆ₐ[ℂ] C) (β : B →⋆ₐ[ℂ] C)
    (V : Submodule ℂ A) [FiniteDimensional ℂ V] (a : I → V) (b : I → B) :
    ‖∑ j, α (a j) * β (b j)‖ ≤ (Module.finrank ℂ V : ℝ) *
      ‖∑ j, (TensorProduct.mapL (π (a j)) (ρ (b j))).completion‖ :=
  SynchronousBinary.GrowthAnalysis.cstar_sum_dimension_bound π hπ ρ hρ α β V a b

theorem growth_commuting_spatial_norm {I A B C H K : Type*} [Fintype I]
    [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : Fin 4 → A) (hP : ∀ i, IsSelfAdjoint (P i))
    (hg : Filter.Tendsto (fun n : ℕ => (Module.finrank ℂ (SynchronousBinary.FourWordSpan.wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) Filter.atTop (nhds 1))
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : Function.Injective π)
    (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (hρ : Function.Injective ρ)
    (α : A →⋆ₐ[ℂ] C) (β : B →⋆ₐ[ℂ] C) (hc : ∀ a b, Commute (α a) (β b))
    (m : ℕ) (hm : 0 < m) (a : I → A) (ha : ∀ j, a j ∈ SynchronousBinary.FourWordSpan.wordSpace (K := ℂ) P m)
    (b : I → B) :
    ‖∑ j, α (a j)*β (b j)‖ ≤ ‖∑ j, (TensorProduct.mapL (π (a j)) (ρ (b j))).completion‖ :=
  SynchronousBinary.GrowthAnalysis.commuting_norm_le_spatial P hP hg π hπ ρ hρ α β hc m hm a ha b

open Filter Topology
open scoped ComplexOrder

theorem contracting_functional_vector_closure
    {I H : Type*} [Fintype I] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : (H →L[ℂ] H) →L[ℂ] ℂ) (hφ : ∀ X, ‖φ X‖ ≤ ‖X‖) (h1 : φ 1 = 1)
    (T : I → H →L[ℂ] H) (hT : ∀ i, (T i).IsSymmetric) :
    (fun i => (φ (T i)).re) ∈ closure (convexHull ℝ {m : I → ℝ | ∃ x : H, ‖x‖ = 1 ∧ ∀ i, m i = (@inner ℂ H (@InnerProductSpace.toInner ℂ H _ _ _) (T i x) x).re}) := by
  exact SynchronousBinary.GrowthAnalysis.functional_moments_mem_vector_closure φ hφ h1 T hT

theorem specified_trace_spatial_vector_realization
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hfaith : ∀ a, τ (star a*a) = 0 → a = 0)
    (P : Fin 4 → A) (hP : ∀ i, IsSelfAdjoint (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (SynchronousBinary.FourWordSpan.wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) atTop (𝓝 1)) :
    Function.Injective τ.gnsStarAlgHom ∧
      ∃ ρ : Aᵐᵒᵖ →⋆ₐ[ℂ] (τ.GNS →L[ℂ] τ.GNS), Function.Injective ρ ∧
        (∀ a b, Commute (τ.gnsStarAlgHom a) (ρ b)) ∧
        (fun ij : Fin 4 × Fin 4 => (τ (P ij.1 * P ij.2)).re) ∈
          closure (convexHull ℝ {m : Fin 4 × Fin 4 → ℝ |
            ∃ ξ : UniformSpace.Completion (TensorProduct ℂ τ.GNS τ.GNS), ‖ξ‖ = 1 ∧
              ∀ ij, m ij = (inner ℂ
                ((TensorProduct.mapL (τ.gnsStarAlgHom (P ij.1))
                  (ρ (MulOpposite.op (P ij.2)))).completion ξ) ξ).re}) := by
  exact SynchronousBinary.GrowthAnalysis.exists_faithful_spatial_vector_realization τ hτ htr hfaith P hP hg

theorem specified_trace_augmented_spatial_mixtures
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hfaith : ∀ a, τ (star a*a) = 0 → a = 0)
    (P : Fin 4 → A) (hP : ∀ i, IsSelfAdjoint (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (SynchronousBinary.FourWordSpan.wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) atTop (𝓝 1)) :
    ∃ ρ : Aᵐᵒᵖ →⋆ₐ[ℂ] (τ.GNS →L[ℂ] τ.GNS), Function.Injective ρ ∧
      (∀ a b, Commute (τ.gnsStarAlgHom a) (ρ b)) ∧
      ∀ ε : ℝ, 0 < ε →
      ∃ (J : Type) (_ : Fintype J) (w : J → ℝ)
        (ξ : J → UniformSpace.Completion (TensorProduct ℂ τ.GNS τ.GNS)),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, ‖ξ j‖ = 1) ∧
        let Q : Option (Fin 4) → A := Option.elim' 1 P
        ∀ ik : Option (Fin 4) × Option (Fin 4),
          |(∑ j, w j * (inner ℂ
            ((TensorProduct.mapL (τ.gnsStarAlgHom (Q ik.1))
              (ρ (MulOpposite.op (Q ik.2)))).completion (ξ j)) (ξ j)).re) -
              (τ (Q ik.1 * Q ik.2)).re| < ε := by
  exact SynchronousBinary.GrowthAnalysis.exists_spatial_trace_mixtures τ hτ htr hfaith P hP hg

open scoped TensorProduct

theorem finite_spatial_projection_compression
    {I J L H K : Type*} [Fintype I] [Fintype J] [Fintype L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P : I → H →L[ℂ] H) (hP : ∀ i, IsStarProjection (P i))
    (R : J → K →L[ℂ] K) (hR : ∀ j, IsStarProjection (R j))
    (ξ : L → UniformSpace.Completion (TensorProduct ℂ H K)) (hξ : ∀ l, ‖ξ l‖ = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Submodule ℂ H) (W : Submodule ℂ K),
      FiniteDimensional ℂ V ∧ FiniteDimensional ℂ W ∧
      ∃ (Q : I → V →L[ℂ] V) (S : J → W →L[ℂ] W) (η : L → V ⊗[ℂ] W),
        (∀ i, (Q i).IsSymmetricProjection) ∧ (∀ j, (S j).IsSymmetricProjection) ∧
        (∀ l, ‖η l‖ = 1) ∧
        ∀ (i : Option I) (j : Option J) l,
          |(inner ℂ (TensorProduct.mapL (Option.elim' 1 Q i) (Option.elim' 1 S j) (η l)) (η l)).re -
            (inner ℂ ((TensorProduct.mapL (Option.elim' 1 P i) (Option.elim' 1 R j)).completion (ξ l)) (ξ l)).re| < ε := by
  exact SynchronousBinary.GrowthAnalysis.exists_finite_spatial_projection_approximation P hP R hR ξ hξ ε hε

theorem specified_trace_nearly_synchronous_finite_models
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hfaith : ∀ a, τ (star a*a) = 0 → a = 0)
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (SynchronousBinary.FourWordSpan.wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) atTop (𝓝 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
      ∃ (J : Type) (_ : Fintype J) (w : J → ℝ)
        (Q : Fin 4 → (EuclideanSpace ℂ (Fin n)) →L[ℂ] (EuclideanSpace ℂ (Fin n)))
        (R : Fin 4 → (EuclideanSpace ℂ (Fin m)) →L[ℂ] (EuclideanSpace ℂ (Fin m))) (η : J → TensorProduct ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin m))),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, ‖η j‖ = 1) ∧
        (∀ i, IsStarProjection (Q i)) ∧ (∀ i, IsStarProjection (R i)) ∧
        (∀ (i j : Option (Fin 4)),
          |(∑ k, w k * (inner ℂ
            (TensorProduct.mapL (Option.elim' 1 Q i) (Option.elim' 1 R j) (η k)) (η k)).re) -
              (τ (Option.elim' 1 P i * Option.elim' 1 P j)).re| < ε) ∧
        ∀ i, ∑ k, w k * ‖TensorProduct.mapL (Q i) 1 (η k) -
          TensorProduct.mapL 1 (R i) (η k)‖^2 < 4*ε := by
  exact SynchronousBinary.GrowthAnalysis.exists_nearly_synchronous_euclidean_trace_model τ hτ htr hfaith P hP hg ε hε

open SynchronousBinary.MatrixAnalysis

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem specified_trace_almost_central_density_models
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1 = 1)
    (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hfaith : ∀ a, τ (star a*a) = 0 → a = 0)
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i))
    (hg : Tendsto (fun n : ℕ => (Module.finrank ℂ (SynchronousBinary.FourWordSpan.wordSpace (K := ℂ) P n) : ℝ)^
      ((1 : ℝ)/n)) atTop (𝓝 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∃ (J : Type) (_ : Fintype J) (w : J → ℝ)
      (M : Fin 4 → Matrix (Fin m) (Fin m) ℂ) (D : J → Matrix (Fin m) (Fin m) ℂ),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      (∀ i, IsStarProjection (M i)) ∧
      (∀ k, 0 ≤ D k) ∧ (∀ k, ∑ a, ∑ b, ‖D k a b‖^2 = 1) ∧
      (∀ k, (D k*D k).trace = 1) ∧
      (∀ (i j : Option (Fin 4)),
        |(∑ k, w k*(Option.elim' 1 M i*Option.elim' 1 M j*(D k*D k)).trace.re) -
          (τ (Option.elim' 1 P i*Option.elim' 1 P j)).re| < ε+2*Real.sqrt ε) ∧
      ∀ i, ∑ k, w k*(∑ a, ∑ b, ‖(M i*D k-D k*M i) a b‖^2) < 8*ε := by
  obtain ⟨m,hm,J,hJ,w,M,D,hw,hw1,hM,hD,hn,ht,he,hc⟩ :=
    SynchronousBinary.GrowthAnalysis.exists_almost_central_density_model τ hτ htr hfaith P hP hg ε hε
  refine ⟨m,hm,J,hJ,w,M,D,hw,hw1,hM,hD,?_,ht,he,?_⟩
  · intro k
    have h := congrArg (fun x : ℝ => x^2) (hn k)
    simpa only [SynchronousBinary.MatrixAnalysis.rectHSNorm_sq,Nat.cast_one,div_one,one_pow] using h
  · simpa only [SynchronousBinary.MatrixAnalysis.rectHSNorm_sq,Nat.cast_one,div_one] using hc

theorem compression_projection_rounding {d : ℕ} (E P : Matrix (Fin d) (Fin d) ℂ)
    (hE : IsStarProjection E) (hP : IsStarProjection P) :
    ∃ F : Matrix (Fin d) (Fin d) ℂ, IsStarProjection F ∧ F ≤ E ∧
      (∑ a, ∑ b, ‖(P*E-F) a b‖^2) ≤ ∑ a, ∑ b, ‖(E*P-P*E) a b‖^2 := by
  refine ⟨matrixHalfProjection (E*P*E),matrixHalfProjection_isStarProjection _,?_,?_⟩
  · exact ((matrixHalfProjection_isStarProjection _).le_iff_mul_eq_left hE).mpr
      (rounded_compression_supported hE hP)
  · simpa only [rectHSNorm_sq,Nat.cast_one,div_one] using rounded_compression_commutator_error hE hP

theorem projection_spectral_coarea {d : ℕ} (D P : Matrix (Fin d) (Fin d) ℂ)
    (hD : Matrix.IsHermitian D) (hP : IsStarProjection P)
    (hn : ∑ a, ∑ b, ‖D a b‖^2 = 1) :
    (∫ s : ℝ, ∑ a, ∑ b,
      ‖((cfc (fun t : ℝ => if s ≤ t^2 then 1 else 0) D)*P -
        P*(cfc (fun t : ℝ => if s ≤ t^2 then 1 else 0) D)) a b‖^2) ≤
      Real.sqrt (∑ a, ∑ b, ‖(D*P-P*D) a b‖^2) := by
  have h := matrixSquareSpectralCut_projection_coarea hD hP
  have hd : rectHSNorm 1 D=1 := by
    have hs := rectHSNorm_sq 1 D
    simp only [Nat.cast_one,div_one,hn] at hs
    nlinarith [rectHSNorm_nonneg 1 D]
  have hm : rectHSNorm 1 (D*P-P*D)=Real.sqrt (∑ a, ∑ b, ‖(D*P-P*D) a b‖^2) := by
    have hs : rectHSNorm 1 (D*P-P*D)^2 = ∑ a, ∑ b, ‖(D*P-P*D) a b‖^2 := by
      simpa only [Nat.cast_one,div_one] using rectHSNorm_sq 1 (D*P-P*D)
    rw [← hs,Real.sqrt_sq (rectHSNorm_nonneg 1 _)]
  rw [hd,one_mul,hm] at h
  simpa only [rectHSNorm_sq,Nat.cast_one,div_one,matrixSquareSpectralCut,spectralStep] using h


theorem projection_corner_normalized_matrix_model {d : ℕ} {I : Type*}
    (E : Matrix (Fin d) (Fin d) ℂ) (hE : IsStarProjection E) (hne : E ≠ 0)
    (P : I → Matrix (Fin d) (Fin d) ℂ) (hP : ∀ i, IsStarProjection (P i))
    (hle : ∀ i, P i ≤ E) :
    SynchronousBinary.MatrixRealizable (fun i j => (P i*P j).trace.re/E.trace.re) := by
  exact SynchronousBinary.MatrixAnalysis.corner_projection_moments_realizable E hE hne P hP hle

theorem four_projection_complex_moments
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (hτ : τ 1=1) (htr : ∀ a b : A, τ (a*b)=τ (b*a))
    (P : Fin 4 → A) (hP : ∀ i, IsStarProjection (P i)) (ε : ℝ) (hε : 0<ε) :
    ∃ d : ℕ, 0<d ∧ ∃ E : Fin 4 → Matrix (Fin d) (Fin d) ℂ,
      (∀ i, IsStarProjection (E i)) ∧
      ∀ i j, ‖τ (P i*P j)-(E i*E j).trace/(d:ℂ)‖ < ε := by
  exact SynchronousBinary.four_projection_complex_approximation τ hτ htr P hP ε hε

end FourChainChecks
