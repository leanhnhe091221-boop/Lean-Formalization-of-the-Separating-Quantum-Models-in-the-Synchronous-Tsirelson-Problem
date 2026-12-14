import ShuffleWord
import Lean.Util.CollectAxioms

/-! Independent statement check in the maximum-error form of Theorem 3.4.
In particular the quantifier over matrices has no operator-norm restriction. -/

open SynchronousBinary SynchronousBinary.Six SynchronousBinary.MatrixAnalysis
open scoped ComplexOrder

-- Check the general statement separately from the existence of a factor witness.
example (M : FiniteModel) (a b c : M.algebra.toStarSubalgebra)
    (h : IsPencilWitness M a b c) : HasBMVGap M a b c := h.bmv_gap

example :
    ∃ (M : FiniteModel) (a b c : M.algebra.toStarSubalgebra),
      VonNeumannFactor.IsFactor M.algebra ∧ VonNeumannProjection.Diffuse M.algebra ∧
      0 ≤ a ∧ ‖a‖ ≤ 1 ∧ 0 ≤ b ∧ ‖b‖ ≤ 1 ∧ a*b = 0 ∧
      (spectrum ℝ a).Finite ∧ (spectrum ℝ b).Finite ∧ IsStarProjection c ∧
      ∃ (F : Finset (Multiset (Fin 3))) (hne : F.Nonempty), (∀ α ∈ F, 0 < α.card) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℕ, 0 < d →
          ∀ Y : Fin 3 → Matrix (Fin d) (Fin d) ℂ, (∀ i, IsSelfAdjoint (Y i)) →
            ε ≤ F.sup' hne (fun α =>
              ‖M.trace (Shuffle.bmv ![a,b,c] α) - (Shuffle.bmv Y α).trace / (d : ℂ)‖) := by
  obtain ⟨M,a,b,c,fac,dif,pa,na,pb,nb,ab,fa,fb,pc,F,ne,pos,ε,hε,gap⟩ :=
    exists_shuffle_word_counterexample
  refine ⟨M,a,b,c,fac,dif,pa,na,pb,nb,ab,fa,fb,pc,F,ne,pos,ε,hε,?_⟩
  intro d hd Y hY
  obtain ⟨α,hα,far⟩ := gap d hd Y hY
  exact far.trans (Finset.le_sup' (fun β =>
    ‖M.trace (Shuffle.bmv ![a,b,c] β) - normalizedTrace (Shuffle.bmv Y β)‖) hα)

example : ¬ SelfAdjointShuffleConjecture := not_selfAdjointShuffleConjecture

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut count : Nat := 0
  let mut checked : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`ShuffleWord).isPrefixOf mod do continue
    checked := checked.push mod
    for name in data.constNames do
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "Unapproved axiom in {name}: {ax}"
      count := count + 1
  for mod in #[`ShuffleWord, `ShuffleWord.Gap, `ShuffleWord.Tracial,
      `ShuffleWord.Factor, `ShuffleWord.Pencil] do
    unless checked.contains mod do throwError "Missing module: {mod}"
  unless count > 0 do throwError "Empty shuffle-word audit"
  for name in #[``Shuffle.pencil_expansion, ``Shuffle.gap_of_obstructed_pencil,
      ``exists_obstructed_contractive_pencil, ``hasBMVGap_iff, ``IsPencilWitness.bmv_gap,
      ``trace_bmv_map, ``bmv_max_error_map, ``exists_obstructed_factor_pencil,
      ``exists_factor_pencil_with_bmv_gap, ``exists_shuffle_word_counterexample,
      ``not_selfAdjointShuffleConjecture] do
    unless (env.find? name).any (·.isTheorem) do throwError "Not a theorem: {name}"
    logInfo m!"PASS: {name} depends on {← collectAxioms name}"
  logInfo m!"PASS: {count} shuffle-word declarations passed the recursive axiom whitelist."
