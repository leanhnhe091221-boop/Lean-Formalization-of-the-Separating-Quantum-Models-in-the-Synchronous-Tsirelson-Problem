import SynchronousBinary.Shared.Traces.FiniteTracialMomentDefinitions
import SynchronousBinary.Shared.Traces.FiniteTracialTensorRealization
import SynchronousBinary.Shared.Correlations.QuantumClosureSynchronousApproximation

/-! The exact finite quantum moment bijection and the normalized full-matrix closure. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.QuantumCorrelations
open CommutingStrategy
open scoped ComplexOrder
variable {ι : Type*}

theorem finiteTensor_tracial_moments {p : Table ι} (hp : FiniteTensorRealizable p)
    (hs : ∀ i a b, a≠b → p i i a b=0) : FiniteTracialRealizable (tableMoments p) := by
  rcases (finiteTensor_synchronous_iff_finite_tracial p).mp ⟨hp,hs⟩ with
    ⟨A,hA,hO,hS,hD,τ,P,h1,htr,hP,ht⟩
  refine ⟨A,hA,hO,hS,hD,τ,P,h1,htr,hP,?_⟩
  intro i j
  simpa only [tableMoments,outcome,if_pos] using ht i j true true

theorem finite_tracial_binaryTable {m : Moments ι} (hm : FiniteTracialRealizable m) :
    FiniteTensorRealizable (binaryTable m) ∧ SynchronousTable (binaryTable m) := by
  rcases hm with ⟨A,hA,hO,hS,hD,τ,P,h1,htr,hP,ht⟩
  have he : m=(fun i j => (τ (P i*P j)).re) := funext fun i => funext (ht i)
  rw [he]
  constructor
  · have h := (finite_tracial_finiteTensor τ h1 htr P hP).1
    convert h using 1
    funext i j a b
    exact (projection_table_identity τ.toLinearMap h1 P
      (fun i => (hP i).isIdempotentElem.eq) i j a b).symm
  · let σ : PositiveTrace A :=
      { toAddHom := {toFun := fun a => (τ a).re
                     map_zero' := by simp
                     map_add' := by intros; simp}
        normalized := by simp [h1]
        cyclic := fun a b => congrArg Complex.re (htr a b)
        positive := fun a => (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg a))).1 }
    exact trace_projection_table σ P (fun i => ⟨(hP i).isIdempotentElem.eq,(hP i).isSelfAdjoint.star_eq⟩)

theorem finite_synchronous_eq_tracial_image :
    {p : Table ι | FiniteTensorRealizable p ∧ SynchronousTable p}=
      binaryTable '' {m : Moments ι | FiniteTracialRealizable m} := by
  ext p
  constructor
  · rintro ⟨hp,hs⟩
    exact ⟨tableMoments p,finiteTensor_tracial_moments hp hs.synchronous,
      binaryTable_reconstruct p hs⟩
  · rintro ⟨m,hm,rfl⟩
    exact finite_tracial_binaryTable hm

theorem finite_synchronous_moment_bijection :
    Set.BijOn (@tableMoments ι)
      {p : Table ι | FiniteTensorRealizable p ∧ SynchronousTable p}
      {m : Moments ι | FiniteTracialRealizable m} := by
  refine ⟨?_,?_,?_⟩
  · rintro p ⟨hp,hs⟩
    exact finiteTensor_tracial_moments hp hs.synchronous
  · intro p hp q hq he
    rw [←binaryTable_reconstruct p hp.2,←binaryTable_reconstruct q hq.2,he]
  · intro m hm
    exact ⟨binaryTable m,finite_tracial_binaryTable hm,rfl⟩

theorem matrixRealizable_finiteTracial {m : Moments ι} (hm : MatrixRealizable m) :
    FiniteTracialRealizable m :=
  finiteTensor_tracial_moments (matrixRealizable_finiteTensor m hm)
    (matrixRealizable_synchronous m hm).synchronous

theorem finite_synchronous_moment_affine_bijection :
    Set.BijOn (@tableMoments ι)
      {p : Table ι | FiniteTensorRealizable p ∧ SynchronousTable p}
      {m : Moments ι | FiniteTracialRealizable m} ∧
    (∀ (p q : Table ι) (t : ℝ), tableMoments (t • p+(1-t) • q)=
      t • tableMoments p+(1-t) • tableMoments q) ∧
    (∀ (m n : Moments ι) (t : ℝ), binaryTable (t • m+(1-t) • n)=
      t • binaryTable m+(1-t) • binaryTable n) := by
  refine ⟨finite_synchronous_moment_bijection,(fun _ _ _ => rfl),?_⟩
  intro m n t
  funext i j a b
  exact binaryTable_affine m n t i j a b

theorem finiteTracial_matrixApproximable [Fintype ι] {m : Moments ι}
    (hm : FiniteTracialRealizable m) : MatrixApproximable m :=
  quantum_closure_matrixApproximable (subset_closure (finite_tracial_binaryTable hm).1)
    (finite_tracial_binaryTable hm).2.synchronous

theorem finite_tracial_closure_eq_matrix_closure [Fintype ι] :
    closure {m : Moments ι | FiniteTracialRealizable m}=
      closure {m : Moments ι | MatrixRealizable m} := by
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    intro m hm
    exact (matrixApproximable_iff_mem_closure m).mp (finiteTracial_matrixApproximable hm)
  · exact closure_mono (fun _ hm => matrixRealizable_finiteTracial hm)

theorem synchronous_quantum_closure_finite_tracial_bijection [Fintype ι] :
    Set.BijOn (@tableMoments ι)
      {p : Table ι | p ∈ closure {q : Table ι | FiniteTensorRealizable q} ∧ SynchronousTable p}
      (closure {m : Moments ι | FiniteTracialRealizable m}) := by
  rw [finite_tracial_closure_eq_matrix_closure]
  exact synchronous_quantum_closure_moment_bijection

end SynchronousBinary.QuantumCorrelations
