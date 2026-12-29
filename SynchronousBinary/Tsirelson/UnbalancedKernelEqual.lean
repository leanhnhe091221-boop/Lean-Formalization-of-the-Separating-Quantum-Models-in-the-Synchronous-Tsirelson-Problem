import SynchronousBinary.Tsirelson.UnbalancedKernel
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases

/-! Proposition 3.3, injectivity in (3.8) at equal coefficients.
For the dual of (3.2) we use ordinary traces on the ambient space.
Two different lifts of a prescribed quotient map differ by a map
whose composition with the corresponding component has square zero. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.FourSubspaces
open Module FourGraded
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {X : Fin 4 → Submodule ℂ V}
set_option maxHeartbeats 900000

omit [FiniteDimensional ℂ V] in
private theorem square_zero_trace (A : End ℂ V) (h : ∀ v, A (A v) = 0) :
    LinearMap.trace ℂ V A = 0 := by
  apply IsNilpotent.eq_zero
  apply LinearMap.isNilpotent_trace_of_isNilpotent
  refine ⟨2,?_⟩
  rw [sq]
  exact LinearMap.ext h

/-- The dual of the restriction map, written on maps into and out of
the ambient space. Testing rank-one maps suffices for nondegeneracy. -/
theorem restriction_dual_injective {Z : Fin 4 → Submodule ℂ V}
    (hsur : Function.Surjective (restriction X Z))
    (F : Fin 4 → End ℂ V)
    (him : ∀ i v, F i v ∈ X i)
    (hk : ∀ i, ∀ v ∈ Z i, F i v = 0)
    (hsum : ∑ i, F i = 0) : ∀ i v, F i v = 0 := by
  have htrace (B : Fin 4 → End ℂ V) :
      ∑ i, LinearMap.trace ℂ V (F i * B i) = 0 := by
    obtain ⟨A,hA⟩ := hsur (fun i => restriction X Z (B i) i)
    have hdiff (i) (v : V) (hv : v ∈ X i) : A v - B i v ∈ Z i := by
      apply (Submodule.Quotient.eq (Z i)).mp
      exact LinearMap.congr_fun (congrFun hA i) (⟨v,hv⟩ : X i)
    have he (i) : LinearMap.trace ℂ V (F i * A) = LinearMap.trace ℂ V (F i * B i) := by
      rw [← sub_eq_zero,← map_sub,← mul_sub]
      apply square_zero_trace
      intro v
      exact hk i _ (hdiff i _ (him i ((A - B i) v)))
    simp only [← he,← map_sum,← Finset.sum_mul,hsum,zero_mul,map_zero]
  intro i v
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  have h := htrace (fun j => if j = i then φ.smulRight v else 0)
  have he : F i * φ.smulRight v = φ.smulRight (F i v) := by
    ext w
    simp [End.mul_apply]
  rw [Finset.sum_eq_single i] at h
  · simpa [he,LinearMap.trace_smulRight] using h
  · intro j _ hji
    simp [hji]
  · simp

private theorem unit_coefficient (i j : Fin 4) (h : j ≠ i) :
    sixWeights (1 : Fin 6 → ℝ) i j = 1 := by
  fin_cases i <;> fin_cases j <;> simp_all [sixWeights]

theorem equal_kernel (hX : Stable X)
    (hs : (∑ i, finrank ℂ (X i)) < 2 * finrank ℂ V)
    (σ : Equiv.Perm (Fin 4)) (F : Fin 4 → End ℂ V)
    (him : ∀ i v, F i v ∈ X i)
    (hk : ∀ i, ∀ v ∈ X (σ i), F i v = 0)
    (hw : ∀ i, ∀ v ∈ X (σ i),
      (∑ j, ((sixWeights (1 : Fin 6 → ℝ) i j : ℝ) : ℂ) • F j v) ∈ X i) :
    ∀ i v, F i v = 0 := by
  apply restriction_dual_injective (restriction_permutation hX hs σ) F him hk
  let Z := X ∘ σ
  have hr : ∑ i, finrank ℂ (Z i) = ∑ i, finrank ℂ (X i) :=
    Equiv.sum_comp σ (fun i => finrank ℂ (X i))
  have hZ : Stable Z := by
    intro A h0 h1
    have h := hX A h0 h1
    simpa only [Z,Function.comp_apply,
      Equiv.sum_comp σ (fun i => finrank ℂ (X i ⊓ A : Submodule ℂ V)),
      Equiv.sum_comp σ (fun i => finrank ℂ (X i))] using h
  let G := ∑ i, F i
  have hG : G ∈ LinearMap.ker (restriction Z X) := by
    apply ker_restriction_iff.mpr
    intro i v hv
    have h := hw i v hv
    suffices G v = ∑ j, ((sixWeights (1 : Fin 6 → ℝ) i j : ℝ) : ℂ) • F j v by
      rw [this]; exact h
    unfold G
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j = i
    · subst j
      simp [hk i v hv]
    simp [unit_coefficient i j hji]
  by_contra hne
  let e := LinearEquiv.ofBijective G (bijective_of_mem_ker hZ hX rfl hr hG hne)
  have hmap (i) : (Z i).map G = X i := map_eq_of_mem_ker hZ hX rfl hr hG hne i
  have htr (i) : LinearMap.trace ℂ V (F i * e.symm.toLinearMap) = 0 := by
    apply square_zero_trace
    intro v
    apply hk i
    have hv : F i (e.symm v) ∈ (Z i).map G := by rw [hmap]; exact him i _
    obtain ⟨w,hw',he⟩ := hv
    change e.symm (F i (e.symm v)) ∈ Z i
    change e w = F i (e.symm v) at he
    rwa [← he,LinearEquiv.symm_apply_apply]
  have hzero := Finset.sum_eq_zero (s := Finset.univ) (fun i _ => htr i)
  have hid : G * e.symm.toLinearMap = LinearMap.id := by
    exact LinearMap.ext fun v => e.apply_symm_apply v
  rw [← map_sum,← Finset.sum_mul,show (∑ i, F i) = G from rfl,hid,
    LinearMap.trace_id,Nat.cast_eq_zero] at hzero
  omega

theorem equal_kernel_condition (D : ℕ) : kernelCondition 1 D := by
  intro V _ _ _ _ X hX hs σ F
  exact equal_kernel hX hs σ F

end SynchronousBinary.Tsirelson.FourSubspaces
