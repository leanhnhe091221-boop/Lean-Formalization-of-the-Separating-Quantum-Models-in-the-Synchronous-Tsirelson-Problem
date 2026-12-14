import SynchronousBinary.SixMeasurements
import Lean.Util.CollectAxioms

/-! Independent, fully expanded statement checks, followed by a failing
recursive axiom audit. No assumption or transfer hypothesis may be added. -/
open SynchronousBinary SynchronousBinary.QuantumCorrelations in
example :
    {p : Table (Fin 6) | p ∈ closure {q : Table (Fin 6) | FiniteTensorRealizable q} ∧ SynchronousTable p} ⊂
      {p : Table (Fin 6) | CommutingRealizable p ∧ SynchronousTable p} :=
  six_question_synchronous_quantum_strict_subset

open SynchronousBinary SynchronousBinary.QuantumCorrelations in
example :
    {p : Table (Fin 6) | p ∈ closure {q : Table (Fin 6) | FiniteTensorRealizable q} ∧ SynchronousTable p} ≠
      {p : Table (Fin 6) | CommutingRealizable p ∧ SynchronousTable p} :=
  six_question_synchronous_quantum_ne

open SynchronousBinary SynchronousBinary.QuantumCorrelations in
example : ∃ p : Table (Fin 6), CommutingRealizable p ∧ SynchronousTable p ∧
    p ∉ closure {q : Table (Fin 6) | FiniteTensorRealizable q} := exists_six_synchronous_separation
open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if name.toString.startsWith "SynchronousBinary.Six." ||
        name.toString.startsWith "_private.SynchronousBinary.Six" then
      let axioms ← collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "Unapproved axiom in {name}: {ax}"
      count := count + 1
  for name in #[``SynchronousBinary.Six.six_strict_iff_exists_nonapproximable,
      ``SynchronousBinary.Six.five_projection_test_in_ultraproduct,
      ``SynchronousBinary.Six.reconstruct_povm_from_pencil,
      ``SynchronousBinary.Six.exists_obstructed_pencil,
      ``SynchronousBinary.Six.exists_obstructed_tangent_data,
      ``SynchronousBinary.Six.exists_obstructed_finite_grid,
      ``SynchronousBinary.Six.exists_obstructed_positive_part_data,
      ``SynchronousBinary.Six.FamilyComparison.matrix_pencil,
      ``SynchronousBinary.Six.QuotientComparison.charge,
      ``SynchronousBinary.Six.exists_absolute_gap,
      ``SynchronousBinary.Six.ClockIntegral.clockD_eq_series,
      ``SynchronousBinary.Six.ClockIntegral.phase_variation,
      ``SynchronousBinary.Six.ClockIntegral.resonance_expansion,
      ``SynchronousBinary.Six.exists_clock_gap,
      ``SynchronousBinary.Six.Word.Code.exists_prime_above,
      ``SynchronousBinary.Six.Word.reciprocal_prime,
      ``SynchronousBinary.Six.Word.exists_algebraic_word,
      ``SynchronousBinary.Six.Word.AlgebraicWord.classify,
      ``SynchronousBinary.Six.Word.AlgebraicWord.short_unique,
      ``SynchronousBinary.Six.Word.AlgebraicWord.two_selectors,
      ``SynchronousBinary.Six.Word.AlgebraicWord.gamma_spec,
      ``SynchronousBinary.Six.Word.AlgebraicWord.period_exact,
      ``SynchronousBinary.Six.Word.AlgebraicWord.residue_separation,
      ``SynchronousBinary.Six.Word.AlgebraicWord.clock_decoding,
      ``SynchronousBinary.Six.Word.AlgebraicWord.four_markings,
      ``SynchronousBinary.Six.Word.AlgebraicWord.chronological_separation,
      ``SynchronousBinary.Six.Word.AlgebraicWord.common_peak,
      ``SynchronousBinary.Six.Word.AlgebraicWord.packed_pvm_test,
      ``SynchronousBinary.Six.Word.two_pvm_clock_test,
      ``SynchronousBinary.Six.Front.Geometry.root_chain,
      ``SynchronousBinary.Six.Flow.Chain.edge_witness,
      ``SynchronousBinary.Six.Flow.Chain.forced,
      ``SynchronousBinary.Six.Word.pulse_behind_cut,
      ``SynchronousBinary.Six.Word.AlgebraicWord.decoded_at_cut,
      ``SynchronousBinary.Six.Word.Atlas.extract,
      ``SynchronousBinary.Six.Word.two_pvm_corner_comparison,
      ``SynchronousBinary.Six.Path.tridiagonal_score,
      ``SynchronousBinary.Six.Word.Atlas.source_score,
      ``SynchronousBinary.Six.Word.Atlas.compare_chart,
      ``SynchronousBinary.Six.CornerMatrices.lift_family,
      ``SynchronousBinary.Six.CornerMatrices.approximate_chart,
      ``SynchronousBinary.Six.Word.finite_path_comparison,
      ``SynchronousBinary.Six.Walls.wall_trace,
      ``SynchronousBinary.Six.Walls.wall_exact,
      ``SynchronousBinary.Six.Walls.wall_expansion,
      ``SynchronousBinary.Six.Walls.single_deletion,
      ``SynchronousBinary.Six.Walls.marginal_limit,
      ``SynchronousBinary.Six.Walls.position_scale,
      ``SynchronousBinary.Six.Walls.realize_distances,
      ``SynchronousBinary.Six.ClockIntegral.Kernel.uniform_series,
      ``SynchronousBinary.Six.Path.Dispersion.zeta_spec,
      ``SynchronousBinary.Six.Path.Dispersion.interaction_limit,
      ``SynchronousBinary.Six.Path.Potential.mixed_trace,
      ``SynchronousBinary.Six.Path.LogTrace.determinant_deriv,
      ``SynchronousBinary.Six.Path.LogTrace.shear,
      ``SynchronousBinary.Six.Path.Dispersion.interaction_eq_fk,
      ``SynchronousBinary.Six.Path.LogTrace.mixed_determinants,
      ``SynchronousBinary.Six.Path.LogTrace.jacobi,
      ``SynchronousBinary.Six.Path.LogTrace.compressed_integral,
      ``SynchronousBinary.Six.Path.WallRemoval.interior_error,
      ``SynchronousBinary.Six.Path.LogTrace.Folding.scaled_bound,
      ``SynchronousBinary.Six.Path.BlockTrace.mixed_free,
      ``SynchronousBinary.Six.Path.BlockTrace.central_wall_limit,
      ``SynchronousBinary.Six.Word.Atlas.quiet_run,
      ``SynchronousBinary.Six.Word.Atlas.weighted_comparison,
      ``SynchronousBinary.Six.Word.Atlas.actual_short,
      ``SynchronousBinary.Six.Word.chart_rates,
      ``SynchronousBinary.Six.Word.Atlas.replace_window,
      ``SynchronousBinary.Six.Word.Atlas.long_only,
      ``SynchronousBinary.Six.Path.Sectors.single_sided_score,
      ``SynchronousBinary.Six.Path.Sectors.auxiliary_score,
      ``SynchronousBinary.Six.Path.Sectors.central_score,
      ``SynchronousBinary.Six.Word.Atlas.WindowPlan.total_score,
      ``SynchronousBinary.Six.Word.Codes.reflected_coords,
      ``SynchronousBinary.Six.Word.AuxLayout.window_tester,
      ``SynchronousBinary.Six.Word.AuxLayout.Realized.whole_replacement,
      ``SynchronousBinary.Six.Word.AuxLayout.Realized.whole_error_zero,
      ``SynchronousBinary.Six.Word.AuxLayout.Realized.central_matrix,
      ``SynchronousBinary.Six.Word.AuxLayout.Realized.left_score,
      ``SynchronousBinary.Six.Word.AuxLayout.Realized.right_score,
      ``SynchronousBinary.Six.Word.AuxLayout.Frame.code_limit,
      ``SynchronousBinary.Six.Word.AuxLayout.fixed_distance_comparison,
      ``SynchronousBinary.Six.Word.scaled_layout,
      ``SynchronousBinary.Six.Word.separated_clock,
      ``SynchronousBinary.Six.Word.uniform_length_limit,
      ``SynchronousBinary.Six.clock_transfer,
      ``SynchronousBinary.Six.six_strict,
      ``SynchronousBinary.Six.Front.tested_source_clock,
      ``SynchronousBinary.Six.Front.actual_trace_expansion,
      ``SynchronousBinary.Six.Front.ideal_trace_expansion,
      ``SynchronousBinary.Six.Front.Geometry.second_order_penalty,
      ``SynchronousBinary.Six.Front.Rows.matched_readings,
      ``SynchronousBinary.Six.Front.Rows.two_estimates,
      ``SynchronousBinary.Six.Front.build_source_clock,
      ``SynchronousBinary.Six.Front.SourceClock.test_at_scale,
      ``SynchronousBinary.Six.Front.DoubleLimit.join_trace,
      ``SynchronousBinary.Six.Front.DoubleLimit.exists_geometry,
      ``SynchronousBinary.Six.Front.SourceClock.commuting_comparison,
      ``SynchronousBinary.Six.Front.Geometry.cubic_path,
      ``SynchronousBinary.Six.Front.Rows.Observed.path_comparison,
      ``SynchronousBinary.Six.Front.SourceClock.phase_path_comparison,
      ``SynchronousBinary.Six.Front.Geometry.recover_phases,
      ``SynchronousBinary.Six.Front.recovered_clock_test,
      ``SynchronousBinary.Six.Front.Geometry.coordinate_recurrence,
      ``SynchronousBinary.Six.Front.Geometry.orbit_return,
      ``SynchronousBinary.Six.Front.Geometry.mixed_entry,
      ``SynchronousBinary.Six.five_rows_common_negative,
      ``SynchronousBinary.Six.inverse_penalty,
      ``SynchronousBinary.Six.Path.folded_resolvent_blocks] do
    logInfo m!"{name}: {← collectAxioms name}"
  for name in #[``SynchronousBinary.QuantumCorrelations.exists_six_synchronous_separation,
      ``SynchronousBinary.QuantumCorrelations.six_question_synchronous_quantum_strict_subset,
      ``SynchronousBinary.QuantumCorrelations.six_question_synchronous_quantum_ne] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do throwError "Unapproved axiom in public endpoint {name}: {ax}"
    unless (env.find? name).any (·.isTheorem) do throwError "Not a theorem: {name}"
    logInfo m!"PASS: {name}; dependencies {axioms}"
  unless count > 0 do throwError "Empty six-question audit"
  logInfo m!"PASS: {count} six-question declarations passed the recursive axiom whitelist."
