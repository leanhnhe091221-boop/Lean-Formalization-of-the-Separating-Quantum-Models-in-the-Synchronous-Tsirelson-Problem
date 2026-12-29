import SynchronousBinary.Tsirelson.RigidExceptions
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Hilbert-space uniqueness. Irreducibility is formulated using closed
common invariant subspaces. A unit vector in the first corner generates
a copy of the given real block, necessarily the whole representation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open scoped InnerProductSpace
universe u
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H
abbrev Space (n : ℕ) := EuclideanSpace ℂ (Site n)

def canonical (M : Mat n) : Op (Space n) := Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Site n) (complexify M)

def Preserves (K : Submodule ℂ H) (S : Op H) := ∀ x ∈ K, S x ∈ K

def Irred (S T U V : Op H) :=
  ∀ K : Submodule ℂ H, IsClosed (K : Set H) →
    Preserves K S → Preserves K T → Preserves K U → Preserves K V → K = ⊥ ∨ K = ⊤

variable {E : Site n → Site n → Op H}

lemma MatrixUnits.first_nonzero [Nontrivial H] (he : MatrixUnits E) : E 0 0 ≠ 0 := by
  intro hz
  have h (i : Site n) : E i i = 0 := by
    calc
      _ = E i 0 * E 0 0 * E 0 i := by rw [he.mul,if_pos rfl,he.mul,if_pos rfl]
      _ = 0 := by rw [hz,mul_zero,zero_mul]
  exact one_ne_zero (he.sum.symm.trans (by simp only [h,Finset.sum_const_zero]))

lemma MatrixUnits.column [Nontrivial H] (he : MatrixUnits E) :
    ∃ v : Site n → H, Orthonormal ℂ v ∧
      ∀ i j k, E i j (v k) = if j=k then v i else 0 := by
  obtain ⟨x,hx⟩ : ∃ x : H, E 0 0 x ≠ 0 := by
    by_contra! h
    exact he.first_nonzero (ContinuousLinearMap.ext h)
  let y := (‖E 0 0 x‖⁻¹:ℂ) • E 0 0 x
  have hy : ‖y‖=1 := norm_smul_inv_norm hx
  have hfix : E 0 0 y = y := by
    unfold y
    rw [map_smul,← mul_apply_eq_comp,he.mul,if_pos rfl]
  refine ⟨fun i => E i 0 y,?_,?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp,he.adj,he.mul]
    split <;> simp [hfix,inner_self_eq_norm_sq_to_K,hy]
  · intro i j k
    rw [← mul_apply_eq_comp,he.mul]
    split <;> rfl

lemma column_preserves (v : Site n → H)
    (hv : ∀ i j k, E i j (v k) = if j=k then v i else 0) (M : Mat n) :
    Preserves (Submodule.span ℂ (Set.range v)) (amplify E M) := by
  let K := Submodule.span ℂ (Set.range v)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,rfl⟩ := hx
    simp only [amplify,sum_apply,smul_apply,hv]
    apply K.sum_mem
    intro i _
    apply K.sum_mem
    intro j _
    rw [← Complex.coe_smul]
    apply K.smul_mem
    split
    · exact Submodule.subset_span (Set.mem_range_self _)
    · exact K.zero_mem
  | zero => rw [map_zero]; exact K.zero_mem
  | add x y _ _ h g => rw [map_add]; exact K.add_mem h g
  | smul c x _ h => rw [map_smul]; exact K.smul_mem c h

lemma column_intertwines (he : MatrixUnits E) (b : OrthonormalBasis (Site n) ℂ H)
    (hb : ∀ i j k, E i j (b k) = if j=k then b i else 0) (M : Mat n) (x : H) :
    b.repr (amplify E M x) = canonical M (b.repr x) := by
  have h (i j k : Site n) : inner ℂ (b i) (E j k x) =
      if j=i then b.repr x k else 0 := by
    rw [←ContinuousLinearMap.adjoint_inner_left,←ContinuousLinearMap.star_eq_adjoint,
      he.adj,hb]
    split <;> simp [b.repr_apply_apply]
  ext i
  change b.repr (amplify E M x) i = ∑ j, (M i j:ℂ) * b.repr x j
  rw [b.repr_apply_apply]
  simp only [amplify,sum_apply,smul_apply,inner_sum,
    ←Complex.coe_smul,inner_smul_right,h]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ hne; simp [hne]

/-- Explicit unitary equivalence to the canonical real block. -/
theorem irreducible_unique (p : Weights n) (hex : Exact.{u} p)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {S T U V : Op H} (hs : IsSelfAdjoint S) (ht : IsSelfAdjoint T)
    (hu : IsSelfAdjoint U) (hv : IsSelfAdjoint V) (hS : S*S=1) (hT : T*T=1)
    (hU : U*U=1) (hV : V*V=1) (hd : Defect p S T U V = 0) (hi : Irred S T U V) :
    Module.finrank ℂ H = 2*n+1 ∧
    ∃ e : H ≃ₗᵢ[ℂ] Space n, ∀ x,
      e (S x) = canonical p.first.S (e x) ∧ e (T x) = canonical p.first.T (e x) ∧
      e (U x) = canonical p.second.S (e x) ∧ e (V x) = canonical p.second.T (e x) := by
  obtain ⟨E,hE,rfl,rfl,rfl,rfl⟩ := hex _ S T U V hs ht hu hv hS hT hU hV hd
  obtain ⟨v,hv',he⟩ := hE.column
  let K := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hc : IsClosed (K : Set H) := K.closed_of_finiteDimensional
  have hk : K ≠ ⊥ := by
    intro hz
    have hmem : v 0 ∈ K := Submodule.subset_span (Set.mem_range_self _)
    rw [hz,Submodule.mem_bot] at hmem
    exact hv'.ne_zero 0 hmem
  have hall : K=⊤ := (hi K hc (column_preserves v he _) (column_preserves v he _)
    (column_preserves v he _) (column_preserves v he _)).resolve_left hk
  let b := OrthonormalBasis.mk hv' hall.ge
  have hb : ∀ i j k, E i j (b k) = if j=k then b i else 0 := by
    simpa only [b,OrthonormalBasis.coe_mk] using! he
  refine ⟨?_,b.repr,fun x => ⟨column_intertwines hE b hb _ x,column_intertwines hE b hb _ x,
    column_intertwines hE b hb _ x,column_intertwines hE b hb _ x⟩⟩
  rw [Module.finrank_eq_card_basis b.toBasis,Fintype.card_fin]

end SynchronousBinary.Tsirelson.Rigid
