import SynchronousBinary.Eight.Kernels.KernelMixtureDefinitions
import SynchronousBinary.Eight.Kernels.KernelOrbitSpan
import SynchronousBinary.Eight.Compression.IndefiniteGramRealization

noncomputable section
namespace SynchronousBinary.PeriodicKernel

def mixtureConstraints (μ : AtomicFunctional) : AtomicFunctional →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun ν := ![ν (fun _ => 1), ν rho, kernelForm μ ν]
  map_add' ν η := by ext i; fin_cases i <;> simp
  map_smul' c ν := by ext i; fin_cases i <;> simp

theorem exists_constrained_kernel_moments (m : ℕ) (Q : Fin m → Fin m → ℝ)
    (hQ : ∀ i j, Q i j=Q j i) :
    ∃ (S : Finset ℕ) (ν : Fin m → AtomicFunctional),
      S.Nonempty ∧ (∀ l∈S, 3≤l) ∧ (∀ j, ν j∈orbitSpan S) ∧
      (∀ j, ν j (fun _ => 1)=0) ∧ (∀ j, ν j rho=0) ∧
      (∀ j, kernelForm (orbitMean S) (ν j)=0) ∧
      (∀ i j, kernelForm (ν i) (ν j)=Q i j) := by
  classical
  obtain ⟨S₀, Vp, Vn, hS₀, hVp₀, hVn₀, hdp, hdn, hp, hn⟩ := kernel_inertia (m+3) (by omega)
  let S := insert 3 S₀
  have hS : ∀ l∈S, 3≤l := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact le_rfl
    · exact hS₀ l hl
  have hVp : Vp≤orbitSpan S := hVp₀.trans (orbitSpan_mono (Finset.subset_insert _ _))
  have hVn : Vn≤orbitSpan S := hVn₀.trans (orbitSpan_mono (Finset.subset_insert _ _))
  let U := orbitSpan S
  let _ : FiniteDimensional ℝ U := orbitSpan_finite S
  let P := Vp.comap U.subtype
  let N := Vn.comap U.subtype
  have hdP : m+3≤Module.finrank ℝ P := by
    rw [(Submodule.comapSubtypeEquivOfLe hVp).finrank_eq, hdp]
  have hdN : m+3≤Module.finrank ℝ N := by
    rw [(Submodule.comapSubtypeEquivOfLe hVn).finrank_eq, hdn]
  have hsymm : (kernelForm.restrict U).IsSymm :=
    ⟨fun x y => kernelForm_orbitSpan_symmetric S x y x.property y.property⟩
  let f := (mixtureConstraints (orbitMean S)).comp U.subtype
  have hpU : ∀ x∈P, x≠0 → 0<(kernelForm.restrict U) x x := by
    intro x hx hne
    change 0<kernelForm (x:AtomicFunctional) x
    exact hp x hx (fun he => hne (Subtype.ext he))
  have hnU : ∀ x∈N, x≠0 → (kernelForm.restrict U) x x<0 := by
    intro x hx hne
    change kernelForm (x:AtomicFunctional) x<0
    exact hn x hx (fun he => hne (Subtype.ext he))
  generalize hBeq : kernelForm.restrict U = B at hsymm hpU hnU
  generalize hfeq : f = g
  have H0 := @constrained_gram_realization U (inferInstance : AddCommGroup U)
    (inferInstance : Module ℝ U) (orbitSpan_finite S)
  have H1 := H0 B hsymm m 3 g P N hdP hdN
  have hreal := H1 hpU hnU Q hQ
  obtain ⟨v, hv0, hv⟩ := hreal
  rw [← hfeq] at hv0
  rw [← hBeq] at hv
  refine ⟨S, fun j => v j, Finset.insert_nonempty _ _, hS, fun j => (v j).property, ?_, ?_, ?_, hv⟩
  · intro j
    exact congrFun (hv0 j) 0
  · intro j
    exact congrFun (hv0 j) 1
  · intro j
    exact congrFun (hv0 j) 2

end SynchronousBinary.PeriodicKernel
