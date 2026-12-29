"""Materialize explicit entry points. Do this only after reviewing source changes.
The verification script never updates the reference statements."""
from pathlib import Path
import json
import re

here = Path(__file__).resolve().parent
root = here.parents[1]
src = root / 'SynchronousBinary' / 'Tsirelson'
prefix = 'SynchronousBinary.Tsirelson.'
groups = {
    'Four': 'exact_four equality_le_four extreme_has_matrix closed_iff_le_four dichotomy_iff_not_E_five dichotomy_of_cycle_reduction',
    'Extreme': 'theorem_1_3',
    'Endpoints': 'approximation_le_four equality_le_three nonclosure_ge_five not_E_six separation_ge_six obstruction_first_limit obstruction_povm no_cycle_of_recovery no_five_of_reduction rational_gap_of_reduction dichotomy_iff',
    'Embedding': 'connes_embeddable_five',
    'EmbeddingMoments': 'ConnesEmbeddable.approximate countable_matrix_limit triple_countable_matrix_limit',
    'Nonclosure': 'five_limit_moments five_nonclosure_moments five_nonclosure',
    'Moments': 'proposition_2_1 E_iff_eq E_iff_density exact_iff_eq E_four lemma_3_1',
    'Small': 'exact_one exact_two exact_three three_hull_characterization',
    'UnbalancedClassification': 'generic_stationary_stability generic_four_rank unbalanced_extreme_realization unbalanced_extreme_classification',
    'UnbalancedFace': 'MarginalPattern.attained',
    'UnbalancedFaceSum': 'four_scalar_sum_moments',
    'BalancedRank': 'balanced_extreme_iff balanced_extreme_least_size',
    'UnbalancedMarginals': 'unbalanced_extreme_marginals extreme_radii',
    'BalancedSpectrum': 'corollary_3_4',
    'Gaps': 'pair_finite_gap five_cycle_gap_of_splitting reduction_of_split_and_transfer dichotomy_of_split_and_transfer corollary_1_5_of_split_and_transfer',
    'RecoveryCycle': 'shifted_cycle_of_C comparison_of_doubled comparison_of_cycle all_E_of_cycle not_pair_comparison not_doubled_comparison not_cycle_of_splitting',
    'RecoveryPOVM': 'matrix_limit_of_approximable exact_povm_of_pair_comparison exact_povm_of_cycle',
    'DualWitness': 'lemma_16_2',
    'RecoveryTransfer': 'first_limit_of_pair_comparison povm_of_pair_comparison all_E_of_pair_comparison',
    'Recovery': 'all_E_of_first_limit',
    'RecoveryMoments': 'all_E_of_povm_transfer',
    'Cycle': 'cycle_from_cstar cycle_odd_weights',
    'EmbeddingOrientation': 'triple_complex_representation',
    'SpectralInfima': 'spectral_test_of_estimates',
    'Reduction': 'cycle_of_clusters cycle_of_variation reduction_of_estimates dichotomy_of_estimates',
    'WeightedInfimumApplications': 'pair_infimum_gap five_cycle_infimum_gap_of_splitting',
    'Consequences': 'rational_separation_iff dichotomy_iff_rational_separation cycle_infima_iff five_gap_iff cycle_reduction_iff introduction_of_estimates',
    'MainTheorems': 'factor_five_tests not_E_five theorem_1_1 theorem_1_2 theorem_1_4 corollary_1_5',
    'SplitAssembly': 'pentagon_splitting theorem_5_1_v2 all_E_of_C not_C',
    'SplitAssemblyGeneral': 'lemma_5_2',
    'PentagonConsequences': 'proposition_6_1 corollary_6_2 corollary_1_5_cycle odd_weighted_gap corollary_18_1_ge_four',
    'EmbeddingConclusion': 'cycle_of_E_five',
    'PentagonalModes': 'lemma_16_1',
    'EmbeddingCriterion': 'lemma_17_1_vonNeumann',
    'SpectralConclusion': 'spectral_test',
    'RationalQuadratic': 'quadratic_spectral_infima',
    'HornConclusion': 'corollary_18_1',
    'Rational': 'upperEntry_five_card rational_five_gap',
    'FiveThreshold': 'theorem_5_1 threshold_comparison',
    'AffineRecovery': 'proposition_7_5',
    'SevenApplications': 'corollary_7_2 corollary_7_6 corollary_7_7',
}
needs_n = {'approximation_le_four','equality_le_three','nonclosure_ge_five','separation_ge_six'}
header = """import SynchronousBinary.Tsirelson
open SynchronousBinary SynchronousBinary.Tsirelson SynchronousBinary.QuantumCorrelations
open Filter SynchronousBinary.MatrixAnalysis SynchronousBinary.Tsirelson.FourSubspaces
open SynchronousBinary.Tsirelson.Recovery SynchronousBinary.Tsirelson.Weighted
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical CStarAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace TsirelsonVerification
"""

def signature(mod, name):
    text = (src / (mod+'.lean')).read_text()
    sig = text.split('\ntheorem '+name+' ', 1)[1].split(':=', 1)[0].strip()
    if mod == 'EmbeddingOrientation':
        sig = sig.replace('M3 A', 'SpectralTest.M3 A').replace('MQ d', 'Orientation.MQ d').replace('Arrow Q','Corners.Arrow Q')
    # Find the top-level colon, respecting types of explicit and implicit arguments.
    depth = 0
    for i,c in enumerate(sig):
        if c in '({[': depth += 1
        if c in ')}]': depth -= 1
        if not depth and c == ':': break
    else: raise ValueError(name)
    args = sig[:i].strip()
    if name in needs_n: args = '{n : ℕ} ' + args
    return ('∀ ' + args + ',\n    ' if args else '') + sig[i+1:].strip()

targets = {}
challenge = solution = header
for mod,names in groups.items():
    comment = '\n/- '+mod+' -/\n'
    if mod == 'AffineRecovery':
        comment += 'open SynchronousBinary.Tsirelson.Binary\n'
    if mod == 'PentagonalModes':
        comment += 'open SynchronousBinary.Tsirelson.AppendixB in\nopen scoped Matrix in\n'
    if mod == 'SplitAssemblyGeneral':
        comment += 'open SynchronousBinary.Tsirelson.Split Matrix in\n'
    challenge += comment
    solution += comment
    for name in names.split():
        target = 'paper_' + name.replace('.','_')
        lib = prefix + name
        targets['TsirelsonVerification.' + target] = lib
        decl = '\ntheorem ' + target + ' :\n    ' + signature(mod,name) + ' :=\n  '
        challenge += decl + 'by exact @' + lib + '\n'
        solution += decl + '@' + lib + '\n'

for module,body in [('TsirelsonChallenge',challenge),('TsirelsonSolution',solution)]:
    (root / (module+'.lean')).write_text(body + '\nend TsirelsonVerification\n')
(here / 'targets.json').write_text(json.dumps(targets, ensure_ascii=False, indent=2)+'\n')
print(len(targets),'explicit statements')
