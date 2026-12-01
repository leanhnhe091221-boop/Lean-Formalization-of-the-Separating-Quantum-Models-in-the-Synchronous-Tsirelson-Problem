# Paper coverage / 论文陈述覆盖

All 37 numbered statements in the supplied source collection are formalized. The table selects review entry points; some statements have several checked conclusions. [coverage.json](../verification/coverage.json) lists **all** associated interfaces, theorem names, supporting modules and mathematical details. Interface counts overlap between rows and must not be summed.

全部 37 条编号陈述均已形式化。下表选取便于审阅的入口，某些陈述有多个结论；完整接口、定理名、依赖模块与数学说明见机器可读覆盖表。各行检查接口有重叠，数量不应相加。

The inventory includes `sections/matrix-limits.tex`, supplied separately from the files included by `main.tex`. Source locations use the original file line numbers.

| Paper label / 论文标签 | Source / 原文 | Review entry / 审阅入口 | Interfaces / 接口数 |
| --- | --- | --- | ---: |
| `lem:clock` | [clock.tex:74](../Synchronous_Binary_Correlations_Source/sections/clock.tex#L74) | [`primitive_word_clock_rigidity`](../Solution.lean#L1701) | 18 |
| `lem:clock-data` | [clock.tex:89](../Synchronous_Binary_Correlations_Source/sections/clock.tex#L89) | [`scalar_clock_identities`](../Solution.lean#L808) | 1 |
| `lem:clock-pair` | [clock.tex:125](../Synchronous_Binary_Correlations_Source/sections/clock.tex#L125) | [`equal_trace_pair_decomposition`](../Solution.lean#L982) | 9 |
| `lem:clock-common` | [clock.tex:171](../Synchronous_Binary_Correlations_Source/sections/clock.tex#L171) | [`matched_clock_common`](../Solution.lean#L890) | 2 |
| `lem:clock-range` | [clock.tex:216](../Synchronous_Binary_Correlations_Source/sections/clock.tex#L216) | [`clock_range_comparison`](../Solution.lean#L834) | 2 |
| `lem:clock-endpoint` | [clock.tex:240](../Synchronous_Binary_Correlations_Source/sections/clock.tex#L240) | [`matched_clock_endpoint`](../Solution.lean#L1067) | 5 |
| `lem:normalize-effects` | [corners.tex:9](../Synchronous_Binary_Correlations_Source/sections/corners.tex#L9) | [`positive_effects_normalization`](../Solution.lean#L98) | 1 |
| `lem:corner-povm` | [corners.tex:29](../Synchronous_Binary_Correlations_Source/sections/corners.tex#L29) | [`hyperfinite_corner_povm_sequence`](../Solution.lean#L3966) | 21 |
| `thm:compression` | [eight.tex:9](../Synchronous_Binary_Correlations_Source/sections/eight.tex#L9) | [`eight_projection_compression`](../Solution.lean#L3527) | 39 |
| `lem:eight-blocks` | [eight.tex:36](../Synchronous_Binary_Correlations_Source/sections/eight.tex#L36) | [`projection_blocks_corner_povm`](../Solution.lean#L124) | 2 |
| `lem:eight-separation` | [eight.tex:79](../Synchronous_Binary_Correlations_Source/sections/eight.tex#L79) | [`associated_povm_separation`](../Solution.lean#L184) | 7 |
| `lem:eight-variation` | [eight.tex:158](../Synchronous_Binary_Correlations_Source/sections/eight.tex#L158) | [`matrix_amplification_trace_expansion`](../Solution.lean#L2182) | 14 |
| `lem:eight-kernel` | [eight.tex:268](../Synchronous_Binary_Correlations_Source/sections/eight.tex#L268) | [`clock_kernel_identities`](../Solution.lean#L202) | 1 |
| `lem:eight-block-coefficients` | [eight.tex:327](../Synchronous_Binary_Correlations_Source/sections/eight.tex#L327) | [`clock_partition_trace_expansion`](../Solution.lean#L2226) | 6 |
| `lem:eight-weights` | [eight.tex:368](../Synchronous_Binary_Correlations_Source/sections/eight.tex#L368) | [`binary_word_trace_encoding`](../Solution.lean#L2250) | 6 |
| `lem:eight-interval` | [eight.tex:418](../Synchronous_Binary_Correlations_Source/sections/eight.tex#L418) | [`interval_word_cycle_estimates`](../Solution.lean#L1957) | 2 |
| `lem:eight-seven` | [eight.tex:459](../Synchronous_Binary_Correlations_Source/sections/eight.tex#L459) | [`hyperfinite_seven_eight_replacement`](../Solution.lean#L3979) | 57 |
| `lem:eight-comparison` | [eight.tex:536](../Synchronous_Binary_Correlations_Source/sections/eight.tex#L536) | [`cycle_comparison_uniform_parameters`](../Solution.lean#L4027)<br>[`hyperfinite_eight_competitor`](../Solution.lean#L4036) | 66 |
| `thm:eight` | [eight.tex:625](../Synchronous_Binary_Correlations_Source/sections/eight.tex#L625) | [`eight_question_strict_separation`](../Solution.lean#L3733) | 1 |
| `thm:four` | [four.tex:8](../Synchronous_Binary_Correlations_Source/sections/four.tex#L8) | [`four_projection_approximation`](../FourSolution.lean#L7)<br>[`four_projection_complex_moments`](../FourChainSolution.lean#L390) | 2 |
| `lem:four-stationary` | [four.tex:26](../Synchronous_Binary_Correlations_Source/sections/four.tex#L26) | [`four_normal_stationary_counterexample`](../Solution.lean#L3763) | 1 |
| `lem:four-nuclear` | [four.tex:90](../Synchronous_Binary_Correlations_Source/sections/four.tex#L90) | [`subexponential_arbitrary_tracial_approximation`](../Solution.lean#L3782) | 1 |
| `lem:four-graded` | [four.tex:157](../Synchronous_Binary_Correlations_Source/sections/four.tex#L157) | [`four_associated_graded_all_degrees`](../Solution.lean#L3750) | 1 |
| `lem:four-specialization` | [four.tex:184](../Synchronous_Binary_Correlations_Source/sections/four.tex#L184) | [`four_complex_equal_specialization`](../Solution.lean#L3757) | 1 |
| `lem:four-special` | [four.tex:207](../Synchronous_Binary_Correlations_Source/sections/four.tex#L207) | [`four_equal_weight_sharp_degree`](../Solution.lean#L3777) | 1 |
| `cor:four` | [four.tex:271](../Synchronous_Binary_Correlations_Source/sections/four.tex#L271) | [`four_question_quantum_closure_synchronous_approximation`](../Solution.lean#L559) | 6 |
| `thm:main` | [introduction.tex:90](../Synchronous_Binary_Correlations_Source/sections/introduction.tex#L90) | [`four_eight_main`](../Solution.lean#L3738) | 1 |
| `lem:matrix-representatives` | [matrix-limits.tex:28](../Synchronous_Binary_Correlations_Source/sections/matrix-limits.tex#L28) | [`hyperfinite_ultrapower_matrix_representatives`](../Solution.lean#L3946) | 30 |
| `lem:eight-ultrapower` | [matrix-limits.tex:52](../Synchronous_Binary_Correlations_Source/sections/matrix-limits.tex#L52) | [`hyperfinite_ultrapower_moment_characterization`](../Solution.lean#L3907) | 35 |
| `prop:moments` | [preliminaries.tex:77](../Synchronous_Binary_Correlations_Source/sections/preliminaries.tex#L77) | [`synchronous_tracial_characterization`](../Solution.lean#L783) | 32 |
| `lem:nonapproximable-family` | [preliminaries.tex:222](../Synchronous_Binary_Correlations_Source/sections/preliminaries.tex#L222) | [`finite_nonapproximable_projection_family`](../Solution.lean#L3725) | 1 |
| `prop:word` | [weights.tex:28](../Synchronous_Binary_Correlations_Source/sections/weights.tex#L28) | [`binary_word_encoding`](../Solution.lean#L1919) | 2 |
| `lem:dyadic-kernel` | [weights.tex:81](../Synchronous_Binary_Correlations_Source/sections/weights.tex#L81) | [`dyadic_kernel`](../Solution.lean#L1732) | 1 |
| `lem:period-pairings` | [weights.tex:112](../Synchronous_Binary_Correlations_Source/sections/weights.tex#L112) | [`period_pairings`](../Solution.lean#L1742) | 1 |
| `lem:kernel-inertia` | [weights.tex:164](../Synchronous_Binary_Correlations_Source/sections/weights.tex#L164) | [`kernel_inertia`](../Solution.lean#L1748) | 1 |
| `lem:weight-mixtures` | [weights.tex:199](../Synchronous_Binary_Correlations_Source/sections/weights.tex#L199) | [`weight_mixtures`](../Solution.lean#L1758) | 1 |
| `lem:interval-distributions` | [weights.tex:252](../Synchronous_Binary_Correlations_Source/sections/weights.tex#L252) | [`interval_word_distributions`](../Solution.lean#L1887) | 13 |
