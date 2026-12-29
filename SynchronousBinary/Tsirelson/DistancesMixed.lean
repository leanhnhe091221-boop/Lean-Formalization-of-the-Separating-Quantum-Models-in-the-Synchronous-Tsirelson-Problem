import SynchronousBinary.Tsirelson.DistancesLabels

/-! Lemma 15.1, from the chain response and the spectral selection of
Lemma 14.1. The finite forms are pulled back to distinct rows of the
physical eigenbasis before their common scalar term is removed. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology Matrix Response
open Distances CommWindow
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Distances
variable {F : Predicate} {L : ℝ}

theorem physical_basis (hf : FaceRules F) (hc : ChainResponse F) (hl : 0 < L) :
    ∃ (v : Bases) (e : Energies), (∀ a, OrthoRows (v a)) ∧
      (∀ a i, Eig (op L a) (e a i) (v a i)) ∧
      ∀ᶠ a in atTop, F _ ((params L a).form (2*a) (v a)) := by
  let S (a : ℕ) := ∃ (v : Family (dim a)) (e : Fin (dim a) → ℝ), OrthoRows v ∧
    (∀ i, Eig ((params L a).K (2*a)) (e i) (v i)) ∧ F _ ((params L a).form (2*a) v)
  have he : ∀ᶠ a in atTop, S a := hf.selected hc hl
  have h (a : ℕ) : ∃ (v : Family (dim a)) (e : Fin (dim a) → ℝ), OrthoRows v ∧
      (∀ i, Eig ((params L a).K (2*a)) (e i) (v i)) ∧ (S a → F _ ((params L a).form (2*a) v)) := by
    by_cases ha : S a
    · obtain ⟨v,e,hv,he,hf⟩ := ha
      exact ⟨v,e,hv,he,fun _ => hf⟩
    · obtain ⟨v,e,hv,he⟩ := real_diagonalization ((params L a).symmetric (2*a))
      exact ⟨v,e,hv,he,fun hs => (ha hs).elim⟩
  choose v e hv hE hF using h
  refine ⟨v,fun a i => (bPhys (2*a) * (params L a).lam)⁻¹ * e a i,hv,?_,
    he.mono fun a ha => hF a ha⟩
  intro a i j
  simp only [op, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  exact congrArg (fun r => (bPhys (2*a) * (params L a).lam)⁻¹ * r) (hE a i j)

variable {d : ℕ}

def restricted (L : ℝ) (v : Bases) (f : Fin d → LabelSeq) (a : ℕ) : Response.Data d :=
  fun i j => ((params L a).form (2*a) (v a) (f i a) (f j a)) / (2*(params L a).lam) -
    (params L a).nu / (2*(params L a).lam)

theorem restricted_mem (hf : FaceRules F) {v : Bases} {f : Fin d → LabelSeq} {a : ℕ}
    (ha : 0 < (params L a).lam) (hv : F _ ((params L a).form (2*a) (v a)))
    (hin : Function.Injective (fun i => f i a)) :
    F _ (restricted L v f a) := by
  let e : Fin d ↪ Fin (dim a) := ⟨fun i => f i a,hin⟩
  have h := hf.restrict e hv
  have h' := hf.scale h (show 0 < (2*(params L a).lam)⁻¹ by positivity)
  apply hf.congr h'
  intro i j
  simp only [contrast,pull,restricted,e,Function.Embedding.coeFn_mk]
  ring

theorem restricted_eventually (hf : FaceRules F) (hl : 0 < L) {v : Bases}
    (hv : ∀ᶠ a in atTop, F _ ((params L a).form (2*a) (v a)))
    {f : Fin d → LabelSeq} {M : Response.Data d}
    (hj : ∀ i j, i ≠ j → Joint L v (f i) (f j) (M i j)) :
    ∀ᶠ a in atTop, F _ (restricted L v f a) := by
  have he : ∀ᶠ a in atTop, ∀ i j, i ≠ j → f i a ≠ f j a := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · exact (hj i j h).1.mono fun _ hh _ => hh
  filter_upwards [hv,he,good_eventually hl] with a ha he' hg
  exact restricted_mem hf hg.1 ha (fun i j hij => by_contra fun hn => he' i j hn hij)

end Distances

theorem mixed_limits {F : Predicate} (hf : FaceRules F) (hc : ChainResponse F)
    (hs : Selection) {ω : Fin 4 → ℝ} {u : Fin 4 → ℤ → ℝ}
    (hω : StrictMono ω) (hu : ∀ i, SimpleMode (ω i) (u i)) :
    MixedLimits F (fun i j => AppendixB.centralForm (u i) (u j)) := by
  intro n m _ _ γ L hg hg' hl
  have hl' : 0 < L := by linarith
  obtain ⟨v,e,hv,he,hf'⟩ := physical_basis hf hc hl'
  obtain ⟨f,hj⟩ := select_labels (hs L hl v e hv he) hω hu n m hg hg' hl
  obtain ⟨N,hN⟩ := eventually_atTop.mp (restricted_eventually hf hl' hf' hj)
  have hφ : StrictMono (fun a => N+a) := fun _ _ h => Nat.add_lt_add_left h _
  refine ⟨fun a => restricted L v f (N+a), fun a => hN _ (Nat.le_add_right _ _),?_⟩
  intro i j hij
  exact (hj i j hij).2.comp hφ.tendsto_atTop

end SynchronousBinary.Tsirelson.Band
