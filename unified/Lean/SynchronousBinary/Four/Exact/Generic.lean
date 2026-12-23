import SynchronousBinary.Four.Exact.RationalTest

/-!
# A uniform open dense set of six coefficients

Only finitely many pairs of ambient and subspace dimension vectors occur
up to the cutoff. Each nonempty class has one representative by Lemma 4.2.
-/
noncomputable section
namespace SynchronousBinary.FourExact
open Module FourGraded Set

private def tests (d : ℕ) (r : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    Set (Fin 6 → ℝ) :=
  {a | ∀ U : System (Fin d → ℂ), Stable U → slope U < 2 →
    (∀ i, finrank ℂ (U i) = r i) → Good (complexWeights a) U (U ∘ σ)}

private lemma tests_open (d : ℕ) (r : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    IsOpen (tests d r σ) := by
  by_cases h : ∃ U : System (Fin d → ℂ), Stable U ∧ slope U < 2 ∧
      ∀ i, finrank ℂ (U i) = r i
  · obtain ⟨U,hu,hs,hr⟩ := h
    have he : tests d r σ = {a | Good (complexWeights a) U (U ∘ σ)} := by
      ext a
      refine ⟨fun h => h U hu hs hr, ?_⟩
      intro ha Z hz hsz hrz
      obtain ⟨e,he⟩ := hz.unique hu hsz rfl (fun i => by rw [dimC, dimC, hrz, hr])
      exact Good.of_equiv e he ha
    rw [he]
    exact isOpen_good U _
  · have he : tests d r σ = univ := eq_univ_of_forall fun _ U hu hs hr =>
      (h ⟨U,hu,hs,hr⟩).elim
    rw [he]
    exact isOpen_univ

/-- The uniform set Ω_D of Proposition 4.3. -/
def omegaSet (D : ℕ) : Set (Fin 6 → ℝ) :=
  ⋂ d : Fin (D+1), ⋂ r : Fin 4 → Fin (D+1), ⋂ σ : Equiv.Perm (Fin 4),
    tests d.val (fun i => (r i).val) σ

theorem omegaSet_open (D : ℕ) : IsOpen (omegaSet D) :=
  isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => tests_open _ _ _

theorem independent_mem_omegaSet (D : ℕ) {a : Fin 6 → ℝ} (ha : AlgebraicIndependent ℚ a) :
    a ∈ omegaSet D := by
  simp only [omegaSet, mem_iInter]
  exact fun _ _ σ U hu hs _ => hu.good_of_rational_test hs σ ha

theorem omegaSet_dense (D : ℕ) : Dense (omegaSet D) :=
  (algebraically_independent_real_dense 6).mono fun _ ha => independent_mem_omegaSet D ha

theorem good_of_mem_omegaSet {D : ℕ} {a : Fin 6 → ℝ} (ha : a ∈ omegaSet D)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hd : finrank ℂ V ≤ D) {U : System V} (hu : Stable U) (hs : slope U < 2)
    (σ : Equiv.Perm (Fin 4)) : Good (complexWeights a) U (U ∘ σ) := by
  let d : Fin (D+1) := ⟨finrank ℂ V, Nat.lt_succ_of_le hd⟩
  let r : Fin 4 → Fin (D+1) :=
    fun i => ⟨finrank ℂ (U i), Nat.lt_succ_of_le ((U i).finrank_le.trans hd)⟩
  let e : V ≃ₗ[ℂ] (Fin d.val → ℂ) := (Module.finBasis ℂ V).equivFun
  let Z := imageSystem U e.toLinearMap
  have hz : Stable Z := hu.of_equiv e (fun _ => rfl)
  have hr (i) : finrank ℂ (Z i) = (r i).val := e.finrank_map_eq (U i)
  have he : slope Z = slope U := by
    have hm : mass Z = mass U := Finset.sum_congr rfl (fun i _ => congrArg Nat.cast (hr i))
    rw [slope, slope, hm, dimC, dimC, e.finrank_eq]
  simp only [omegaSet, mem_iInter] at ha
  exact Good.of_equiv e (fun _ => rfl) (ha d r σ Z hz (he.trans_lt hs) hr)

end SynchronousBinary.FourExact
