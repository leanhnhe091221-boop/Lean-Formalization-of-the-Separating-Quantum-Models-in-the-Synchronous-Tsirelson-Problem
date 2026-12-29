import SynchronousBinary.Tsirelson.UnbalancedKernelEqual
import SynchronousBinary.Tsirelson.UnbalancedKernelDensity
import SynchronousBinary.Tsirelson.UnbalancedKernelClasses

/-! Proposition 3.3, generic injectivity of (3.8). The domain is the
subspace of tuples with prescribed images and kernels, and the codomain
is a product of quotient-valued Hom spaces. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.FourSubspaces
open Module FourGraded
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (X : Fin 4 → Submodule ℂ V) (σ : Equiv.Perm (Fin 4))
set_option maxHeartbeats 1500000

def kernelDomain : Submodule ℂ (Fin 4 → End ℂ V) where
  carrier := {F | (∀ i v, F i v ∈ X i) ∧ (∀ i, ∀ v ∈ X (σ i), F i v = 0)}
  zero_mem' := by simp
  add_mem' := by
    intro F G hF hG
    exact ⟨fun i v => (X i).add_mem (hF.1 i v) (hG.1 i v),
      fun i v hv => by simp [hF.2 i v hv,hG.2 i v hv]⟩
  smul_mem' := by
    intro a F hF
    exact ⟨fun i v => (X i).smul_mem a (hF.1 i v),
      fun i v hv => by simp [hF.2 i v hv]⟩

def kernelTest (a : Fin 6 → ℝ) :
    kernelDomain X σ →ₗ[ℂ] (∀ i, X (σ i) →ₗ[ℂ] V ⧸ X i) where
  toFun F i := (X i).mkQ.comp ((∑ j, ((sixWeights a i j : ℝ) : ℂ) •
    (F.val j)).comp (X (σ i)).subtype)
  map_add' := by
    intro F G
    funext i
    ext v
    simp only [LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_add,
      Pi.add_apply,LinearMap.add_apply,smul_add,Finset.sum_add_distrib,map_add]
  map_smul' := by
    intro c F
    funext i
    ext v
    simp [smul_comm _ c,Finset.smul_sum]

theorem kernelTest_apply (a : Fin 6 → ℝ) (F : kernelDomain X σ) (i : Fin 4)
    (v : X (σ i)) :
    kernelTest X σ a F i v = (X i).mkQ
      (∑ j, ((sixWeights a i j : ℝ) : ℂ) • F.val j v) := by
  simp only [kernelTest,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,
    Submodule.subtype_apply,LinearMap.sum_apply,LinearMap.smul_apply]

theorem kernelTest_injective_iff (a : Fin 6 → ℝ) :
    Function.Injective (kernelTest X σ a) ↔ kernelAt X σ a := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  constructor
  · intro h F hF hK hw
    let G : kernelDomain X σ := ⟨F,hF,hK⟩
    have he : kernelTest X σ a G = 0 := by
      funext i
      ext v
      rw [kernelTest_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hw i v v.property)
    intro i v
    exact LinearMap.congr_fun (congrFun (congrArg Subtype.val (h G he)) i) v
  · intro h F hF
    have hw (i) (v) (hv : v ∈ X (σ i)) :
        (∑ j, ((sixWeights a i j : ℝ) : ℂ) • F.val j v) ∈ X i := by
      have he := LinearMap.congr_fun (congrFun hF i) (⟨v,hv⟩ : X (σ i))
      rw [kernelTest_apply] at he
      exact (Submodule.Quotient.mk_eq_zero _).mp he
    exact Subtype.ext (funext fun i => LinearMap.ext (h F.val F.property.1 F.property.2 hw i))

private theorem weight_expansion (a : Fin 6 → ℝ) (i j : Fin 4) :
    (∑ k, (a k : ℂ) * ((sixWeights (Pi.single k 1) i j : ℝ) : ℂ)) =
      ((sixWeights a i j : ℝ) : ℂ) := by
  fin_cases i <;> fin_cases j <;> simp [sixWeights,Pi.single_apply,apply_ite Complex.ofReal,mul_ite]

theorem kernelTest_expansion (a : Fin 6 → ℝ) :
    kernelTest X σ a = ∑ k, (a k : ℂ) • kernelTest X σ (Pi.single k 1) := by
  apply LinearMap.ext
  intro F
  funext i
  apply LinearMap.ext
  intro v
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
    kernelTest_apply,map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul,weight_expansion]

theorem generic_kernel_fixed [FiniteDimensional ℂ V] (hX : Stable X)
    (hs : (∑ i, finrank ℂ (X i)) < 2 * finrank ℂ V) :
    ∃ S : Set (Fin 6 → ℝ), IsOpen S ∧ Dense S ∧ ∀ a ∈ S, kernelAt X σ a := by
  have h1 : Function.Injective (kernelTest X σ 1) :=
    (kernelTest_injective_iff X σ _).mpr (equal_kernel hX hs σ)
  obtain ⟨S,hS,hd,hi⟩ := generic_injective (kernelTest X σ) 0
    (fun k => kernelTest X σ (Pi.single k 1))
    (fun a => by rw [zero_add,kernelTest_expansion X σ a]) h1
  exact ⟨S,hS,hd,fun a ha => (kernelTest_injective_iff X σ a).mp (hi a ha)⟩

/-- A single open dense set works for every system through the size bound. -/
theorem generic_kernel (D : ℕ) :
    ∃ Ω : Set (Fin 6 → ℝ), IsOpen Ω ∧ Dense Ω ∧ ∀ a ∈ Ω, kernelCondition a D := by
  apply generic_kernel_of_fixed D
  intro W _ _ _ Y hY hs τ
  exact generic_kernel_fixed Y τ hY hs

end SynchronousBinary.Tsirelson.FourSubspaces
