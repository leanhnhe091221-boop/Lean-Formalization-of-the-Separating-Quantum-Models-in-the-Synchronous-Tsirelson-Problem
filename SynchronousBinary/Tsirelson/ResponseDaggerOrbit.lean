import SynchronousBinary.Tsirelson.ResponseDaggerLimit

/-! Simultaneous change of physical representative and eigenbasis.
The Penrose expression is intrinsic on the whole unitary orbit. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open MatrixAnalysis Matrix Band Filter Topology
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Isometry
variable {T S : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ T] [FiniteDimensional ℝ S]

theorem dagger_transport (U : T ≃ₗᵢ[ℝ] S) (H : T →ₗ[ℝ] T) (K : S →ₗ[ℝ] S)
    (hk : ∀ x, U (H x) = K (U x)) (x : T) :
    U (dagger H x) = dagger K (U x) := by
  let D := U.toLinearEquiv.toLinearMap.comp ((dagger H).comp U.symm.toLinearEquiv.toLinearMap)
  have hd (x : T) : D (U x) = U (dagger H x) :=
    congrArg (fun y => U (dagger H y)) (U.symm_apply_apply x)
  have h := dagger_spec H
  have he : IsDagger K D := by
    constructor
    · intro y
      obtain ⟨x,rfl⟩ := U.surjective y
      rw [←hk,hd,←hk,h.hjh]
    · intro y
      obtain ⟨x,rfl⟩ := U.surjective y
      rw [hd,←hk,hd,h.jhj]
    · intro y z
      obtain ⟨x,rfl⟩ := U.surjective y
      obtain ⟨w,rfl⟩ := U.surjective z
      change ⟪K (D (U x)),U w⟫ = ⟪U x,K (D (U w))⟫
      rw [hd,hd,←hk,←hk,
        U.inner_map_map,U.inner_map_map]
      exact h.hj x w
    · intro y z
      obtain ⟨x,rfl⟩ := U.surjective y
      obtain ⟨w,rfl⟩ := U.surjective z
      change ⟪D (K (U x)),U w⟫ = ⟪U x,D (K (U w))⟫
      rw [←hk,←hk,hd,hd,
        U.inner_map_map,U.inner_map_map]
      exact h.jh x w
  rw [←he.unique (dagger_spec K),hd]

end Isometry

namespace Full
variable {d : ℕ}
variable (φ : CMatrix d ≃⋆ₐ[ℂ] CMatrix d)

theorem matrix_smul (a : ℝ) (X : CMatrix d) : φ (a • X) = a • φ X :=
  φ.toAlgEquiv.toLinearEquiv.toLinearMap.map_smul_of_tower a X

variable {R S : Tuple d} (hφ : ∀ i, φ (R i) = S i)

def carry (hφ : ∀ i, φ (R i) = S i) : Tangent R →ₗ[ℝ] Tangent S where
  toFun x := (show ↥(tangent S) from ⟨φ ∘ val x, by
    intro i
    constructor
    · change star (φ (val x i)) = φ (val x i)
      rw [←map_star,show star (val x i) = _ from (val_mem x i).1]
    · simpa only [Function.comp_apply,map_add,map_mul,hφ] using!
        congrArg φ (val_mem x i).2⟩)
  map_add' x y := by
    apply val_inj
    change φ ∘ val (x+y) = (φ ∘ val x) + (φ ∘ val y)
    ext i : 1
    simp
  map_smul' t x := by
    apply val_inj
    change φ ∘ val (t • x) = t • (φ ∘ val x)
    ext i : 1
    simp [matrix_smul]

theorem carry_val (x : Tangent R) (i : Fin 4) : val (carry φ hφ x) i = φ (val x i) := rfl

theorem carry_inner (x y : Tangent R) : ⟪carry φ hφ x,carry φ hφ y⟫ = ⟪x,y⟫ := by
  rw [tangent_inner,tangent_inner]
  simp only [carry_val,←map_mul,Matrix.trace_map]

def carryIso (hφ : ∀ i, φ (R i) = S i) : Tangent R ≃ₗᵢ[ℝ] Tangent S where
  toLinearEquiv := LinearEquiv.ofBijective (carry φ hφ) (by
    constructor
    · intro x y he
      apply val_inj
      funext i
      apply φ.injective
      exact congrArg (fun z : Tangent S => val z i) he
    · intro y
      have hi (i) : φ.symm (S i) = R i := by rw [←hφ,φ.symm_apply_apply]
      refine ⟨carry φ.symm hi y,val_inj ?_⟩
      funext i
      rw [carry_val,carry_val,φ.apply_symm_apply])
  norm_map' x := by
    have hh := carry_inner φ hφ x x
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

theorem iso_val (x : Tangent R) (i : Fin 4) :
    val (carryIso φ hφ x) i = φ (val x i) := rfl

theorem hessian_carry (c : Edges) (G : Tuple d) (x : Tangent R) :
    carryIso φ hφ (hessian c R G x) =
      hessian c S (φ ∘ G) (carryIso φ hφ x) := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨v,rfl⟩ := (carryIso φ hφ).surjective y
  rw [(carryIso φ hφ).inner_map_map,hessian_pair,hessian_pair]
  have he (i) : Lift.action c S (φ ∘ G) (val (carryIso φ hφ x)) i =
      φ (Lift.action c R G (val x) i) := by
    simp only [Lift.action,iso_val,map_add,map_sum,map_sub,map_mul,map_one,
      matrix_smul,hφ,Function.comp_apply]
  simp only [he,iso_val,←map_mul,Matrix.trace_map]

theorem observation_carry (E : Fin d → CMatrix d) (x : Tangent R) :
    observe S (φ ∘ E) (carryIso φ hφ x) = observe R E x := by
  ext i
  simp only [observe_apply,Function.comp_apply,iso_val,←map_sum,←map_mul,Matrix.trace_map]

theorem fullResponse_orbit (hφ : ∀ i, φ (R i) = S i) (c : Edges) (G : Tuple d)
    (E : Fin d → CMatrix d) :
    fullResponse c R G E = fullResponse c S (φ ∘ G) (φ ∘ E) := by
  let U := carryIso φ hφ
  have hL (y : Coords d) : U ((observe R E).adjoint y) =
      (observe S (φ ∘ E)).adjoint y := by
    apply ext_inner_right ℝ
    intro z
    obtain ⟨x,rfl⟩ := U.surjective z
    rw [U.inner_map_map,LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_left,
      show observe S (φ ∘ E) (U x) = _ from observation_carry φ hφ E x]
  have hd := dagger_transport U _ _ (hessian_carry φ hφ c G)
  funext i j
  unfold fullResponse
  dsimp only [LinearMap.comp_apply]
  rw [←hL,←hd]
  exact congrArg (fun y : Coords d => y i) (observation_carry φ hφ E _).symm

end Full
end SynchronousBinary.Tsirelson.Response
