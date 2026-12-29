import SynchronousBinary.Tsirelson.RigidCanonical
import SynchronousBinary.HilbertMatrixDefinitions

/-! Simultaneous unitary decomposition of every Hilbert-space representation
as the canonical block tensored with the identity on one closed corner. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
universe u
variable {n : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {E : Site n → Site n → Op H}

abbrev Corner (E : Site n → Site n → Op H) := (E 0 0 - 1).ker
abbrev Multiplicity (E : Site n → Site n → Op H) := HilbertMatrix.Space (Site n) (Corner E)

omit [CompleteSpace H] in
lemma corner_fixed {x : H} : x ∈ Corner E ↔ E 0 0 x = x := by
  change (E 0 0-1) x = 0 ↔ _
  change E 0 0 x-x=0 ↔ _
  exact sub_eq_zero

def decompose (he : MatrixUnits E) : H →ₗ[ℂ] Multiplicity E where
  toFun x := WithLp.toLp 2 fun i => ⟨E 0 i x,corner_fixed.mpr (by
    rw [←mul_apply_eq_comp,he.mul,if_pos rfl])⟩
  map_add' x y := by
    ext i
    exact map_add (E 0 i) _ _
  map_smul' c x := by
    ext i
    exact map_smul (E 0 i) _ _

lemma decompose_inner (he : MatrixUnits E) (x y : H) :
    inner ℂ (decompose he x) (decompose he y) = inner ℂ x y := by
  rw [PiLp.inner_apply]
  change (∑ i, inner ℂ (E 0 i x) (E 0 i y)) = _
  simp only [←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,
    ←mul_apply_eq_comp,he.adj,he.mul,if_true]
  rw [← inner_sum,← sum_apply,he.sum]
  rfl

lemma decompose_surj (he : MatrixUnits E) : Function.Surjective (decompose he) := by
  intro y
  refine ⟨∑ i, E i 0 (y i),?_⟩
  ext j
  change E 0 j (∑ i, E i 0 (y i)) = (y j : H)
  rw [map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [←mul_apply_eq_comp,he.mul,if_pos rfl]
    exact corner_fixed.mp (y j).property
  · intro k _ hk
    rw [←mul_apply_eq_comp,he.mul,if_neg hk.symm]
    rfl

def decomposeUnitary (he : MatrixUnits E) : H ≃ₗᵢ[ℂ] Multiplicity E :=
  LinearIsometryEquiv.ofSurjective ((decompose he).isometryOfInner (decompose_inner he))
    (decompose_surj he)

lemma decompose_intertwines (he : MatrixUnits E) (M : Mat n) (x : H) (i : Site n) :
    decomposeUnitary he (amplify E M x) i =
      ∑ j, (M i j:ℂ) • decomposeUnitary he x j := by
  have h : E 0 i * amplify E M = ∑ j, M i j • E 0 j := by
    rw [amplify,Finset.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp only [Finset.mul_sum,mul_smul_comm,he.mul,if_true]
    · intro k _ hk
      simp only [Finset.mul_sum,mul_smul_comm,he.mul,if_neg hk.symm,smul_zero,Finset.sum_const_zero]
  apply Subtype.ext
  rw [Submodule.coe_sum]
  change E 0 i (amplify E M x) = ∑ j, (M i j:ℂ) • E 0 j x
  rw [←mul_apply_eq_comp,h]
  simp only [sum_apply,smul_apply,Complex.coe_smul]

theorem hilbert_amplification (p : Weights n) (hex : Exact.{u} p) [Nontrivial H]
    {S T U V : Op H} (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hu : IsSelfAdjoint U) (hv : IsSelfAdjoint V) (hS : S*S=1) (hT : T*T=1)
    (hU : U*U=1) (hV : V*V=1) (hd : Defect p S T U V = 0) :
    ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧
    ∃ e : H ≃ₗᵢ[ℂ] HilbertMatrix.Space (Site n) K, ∀ x i,
      e (S x) i = (∑ j, (p.first.S i j:ℂ) • e x j) ∧
      e (T x) i = (∑ j, (p.first.T i j:ℂ) • e x j) ∧
      e (U x) i = (∑ j, (p.second.S i j:ℂ) • e x j) ∧
      e (V x) i = (∑ j, (p.second.T i j:ℂ) • e x j) := by
  obtain ⟨E,hE,rfl,rfl,rfl,rfl⟩ := hex _ S T U V hs ht hu hv hS hT hU hV hd
  exact ⟨Corner E,(E 0 0-1).isClosed_ker,decomposeUnitary hE,fun x i =>
    ⟨decompose_intertwines hE _ x i,decompose_intertwines hE _ x i,
      decompose_intertwines hE _ x i,decompose_intertwines hE _ x i⟩⟩

end SynchronousBinary.Tsirelson.Rigid
