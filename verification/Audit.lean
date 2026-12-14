import SynchronousBinary
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut declarations : Nat := 0
  for (name, info) in env.constants.toList do
    if name.toString.startsWith "SynchronousBinary." ||
        name.toString.startsWith "_private.SynchronousBinary." then
      for ax in (← collectAxioms name) do
        unless allowed.contains ax do
          throwError "Unapproved axiom in {name}: {ax}"
      declarations := declarations + 1
      if info.isTheorem then
        theorems := theorems + 1
  unless theorems > 0 do
    throwError "Empty project audit"
  logInfo m!"PASS: {theorems} theorem declarations, {declarations} total project declarations; only propext, Classical.choice, Quot.sound."

-- Both parts of the introduction theorem and the finite nonapproximable
-- family are included. Exact coverage of the other statements is recorded separately.
#check SynchronousBinary.binaryTable_approximation_iff
#check SynchronousBinary.matrixRealizable_synchronous
#check SynchronousBinary.anticommutator_commutes_third
#check SynchronousBinary.kernel_negative_direction
#check SynchronousBinary.FourWordSpan.four_wordSpace_finrank_le
#check SynchronousBinary.FourSpecialization.rational_rank_le_generic
#check SynchronousBinary.FourStationarity.commute_of_unitary_maximum

#check SynchronousBinary.FourGraded.associated_graded_dimension_le

#check SynchronousBinary.FourGraded.filtered_dimension_le

#check SynchronousBinary.FourGraded.degreeQuotient_finrank

#check SynchronousBinary.FourGraded.degreeQuotient_specialization

#check SynchronousBinary.FourGraded.stationary_filtration_specialization

#check SynchronousBinary.FourGraded.equalWeight_degree_polynomial_bound
#check SynchronousBinary.FourGraded.generic_stationary_polynomial_growth
#check SynchronousBinary.FourGraded.generic_stationary_subexponential_growth
#check SynchronousBinary.FourGraded.generic_unitary_maximum_subexponential_growth
#check SynchronousBinary.FourGraded.exists_generic_weights_in_open
#check SynchronousBinary.FourGraded.exists_generic_separated_maximum
#check SynchronousBinary.FourGraded.cstar_objective_maximum_subexponential_growth
#check SynchronousBinary.matrixApproximable_iff_mem_closure
#check SynchronousBinary.matrixApproximable_isCompact
#check SynchronousBinary.matrixApproximable_convex
#check SynchronousBinary.FourGraded.exists_generic_matrix_separator

#check SynchronousBinary.TracialWords.exists_faithful_realization
#check SynchronousBinary.TracialWords.faithful_tracial_moments_isCompact
#check SynchronousBinary.FourGraded.counterexample_has_subexponential_realization

#check SynchronousBinary.GrowthAnalysis.exists_unit_basis_coordinates
#check SynchronousBinary.GrowthAnalysis.cstar_sum_dimension_bound
#check SynchronousBinary.GrowthAnalysis.commuting_norm_le_spatial

#check SynchronousBinary.GrowthAnalysis.exists_faithful_spatial_vector_realization
#check SynchronousBinary.GrowthAnalysis.functional_moments_mem_vector_closure
#check SynchronousBinary.GrowthAnalysis.exists_spatial_trace_mixtures
#check SynchronousBinary.GrowthAnalysis.exists_nearly_synchronous_euclidean_trace_model
#check SynchronousBinary.GrowthAnalysis.exists_finite_spatial_projection_approximation

#check SynchronousBinary.GrowthAnalysis.exists_spectral_rounding_trace_model
#check SynchronousBinary.MatrixAnalysis.rounded_compression_commutator_error
#check SynchronousBinary.MatrixAnalysis.weighted_projection_spectral_coarea_lt
#check SynchronousBinary.MatrixAnalysis.corner_projection_moments_realizable

#check SynchronousBinary.GrowthAnalysis.subexponential_trace_matrixApproximable
#check SynchronousBinary.four_projection_matrixApproximable
#check SynchronousBinary.four_projection_complex_approximation

#check SynchronousBinary.Construction.sigma_matrix_J_eq_one
#check SynchronousBinary.exists_finite_projection_uniform_gap
#check SynchronousBinary.QuantumCorrelations.eight_question_synchronous_quantum_strict_subset
#check SynchronousBinary.QuantumCorrelations.four_eight_main

#check SynchronousBinary.FourGraded.associated_word_degree_dimension_le
#check SynchronousBinary.FourGraded.real_six_weights_equal_specialization
#check SynchronousBinary.FourGraded.normal_stationary_counterexample

#check SynchronousBinary.FourGraded.paper_equal_weights_degree_sharp
#check SynchronousBinary.GrowthAnalysis.arbitrary_tracial_subexponential_matrixApproximable

#check SynchronousBinary.TracialUltrapower.ultratrace_faithful
#check SynchronousBinary.TracialUltrapower.diagonal_injective

#check SynchronousBinary.Hyperfinite.isFactor
#check SynchronousBinary.Hyperfinite.diffuse
#check SynchronousBinary.Hyperfinite.every_matrix_dimension
#check SynchronousBinary.Hyperfinite.finite_stage_weak_density
#check SynchronousBinary.Hyperfinite.ultrapowerTrace_faithful

#check SynchronousBinary.Hyperfinite.finite_positive_contraction_approximation
#check SynchronousBinary.Hyperfinite.finite_projection_approximation
#check SynchronousBinary.Hyperfinite.ultrapower_projection_matrix_representatives
#check SynchronousBinary.Hyperfinite.finite_tracial_closure_iff_ultrapower_realization

#check SynchronousBinary.TracialUltrapower.exists_normal_tracial_ultrapower
#check SynchronousBinary.Hyperfinite.ultrapowerAlgebra_isFactor
#check SynchronousBinary.Hyperfinite.ultrapowerAlgebra_diffuse
#check SynchronousBinary.Hyperfinite.normal_ultrapower_matrix_representatives

#check SynchronousBinary.Hyperfinite.normal_ultrapower_corner_povm_sequence
#check SynchronousBinary.IntervalWord.hyperfinite_seven_eight_replacement
#check SynchronousBinary.IntervalWord.cycle_comparison_uniform_parameters
#check SynchronousBinary.IntervalWord.hyperfinite_eight_competitor

-- Revised six-measurement endpoint, without a transfer premise.
#check SynchronousBinary.QuantumCorrelations.six_question_synchronous_quantum_strict_subset
#check SynchronousBinary.QuantumCorrelations.six_question_synchronous_quantum_ne
