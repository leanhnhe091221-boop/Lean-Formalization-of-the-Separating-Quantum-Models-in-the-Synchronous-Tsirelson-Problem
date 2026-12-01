import SynchronousBinary.FiniteTensorCompression

/-! Transport finite spatial projection models to explicit complex Euclidean spaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.GrowthAnalysis
open scoped TensorProduct InnerProductSpace

abbrev LocalSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev BipartiteSpace (n m : ℕ) := LocalSpace n ⊗[ℂ] LocalSpace m

lemma tensor_conjugate_apply {H K V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (e : H ≃ₗᵢ[ℂ] V) (f : K ≃ₗᵢ[ℂ] W)
    (P : H →L[ℂ] H) (R : K →L[ℂ] K) (x : H ⊗[ℂ] K) :
    TensorProduct.mapL (e.conjStarAlgEquiv P) (f.conjStarAlgEquiv R)
      (TensorProduct.mapIsometry e.toLinearIsometry f.toLinearIsometry x) =
      TensorProduct.mapIsometry e.toLinearIsometry f.toLinearIsometry (TensorProduct.mapL P R x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp

lemma tensor_conjugate_inner {H K V W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (e : H ≃ₗᵢ[ℂ] V) (f : K ≃ₗᵢ[ℂ] W)
    (P : H →L[ℂ] H) (R : K →L[ℂ] K) (x : H ⊗[ℂ] K) :
    inner ℂ (TensorProduct.mapL (e.conjStarAlgEquiv P) (f.conjStarAlgEquiv R)
      (TensorProduct.mapIsometry e.toLinearIsometry f.toLinearIsometry x))
      (TensorProduct.mapIsometry e.toLinearIsometry f.toLinearIsometry x) =
      inner ℂ (TensorProduct.mapL P R x) x := by
  rw [tensor_conjugate_apply]
  exact (TensorProduct.mapIsometry e.toLinearIsometry f.toLinearIsometry).inner_map_map _ _

lemma tensor_unit_finrank_pos {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (x : H ⊗[ℂ] K) (hx : ‖x‖ = 1) : 0 < Module.finrank ℂ H ∧ 0 < Module.finrank ℂ K := by
  constructor
  · by_contra hn
    have hz : Module.finrank ℂ H = 0 := Nat.eq_zero_of_not_pos hn
    letI : Subsingleton H := Module.finrank_zero_iff.mp hz
    have h0 : x = 0 := Subsingleton.elim _ _
    simpa [h0] using hx
  · by_contra hn
    have hz : Module.finrank ℂ K = 0 := Nat.eq_zero_of_not_pos hn
    letI : Subsingleton K := Module.finrank_zero_iff.mp hz
    have h0 : x = 0 := Subsingleton.elim _ _
    simpa [h0] using hx

theorem exists_euclidean_tensor_projection_model
    {I J L H K : Type*} [Fintype I] [Fintype J] [Nonempty L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
    (P : I → H →L[ℂ] H) (hP : ∀ i, (P i).IsSymmetricProjection)
    (R : J → K →L[ℂ] K) (hR : ∀ j, (R j).IsSymmetricProjection)
    (ξ : L → H ⊗[ℂ] K) (hξ : ∀ l, ‖ξ l‖ = 1) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
      ∃ (Q : I → LocalSpace n →L[ℂ] LocalSpace n)
        (S : J → LocalSpace m →L[ℂ] LocalSpace m) (η : L → BipartiteSpace n m),
        (∀ i, IsStarProjection (Q i)) ∧ (∀ j, IsStarProjection (S j)) ∧
        (∀ l, ‖η l‖ = 1) ∧
        ∀ (i : Option I) (j : Option J) l,
          inner ℂ (TensorProduct.mapL (Option.elim' 1 Q i) (Option.elim' 1 S j) (η l)) (η l) =
          inner ℂ (TensorProduct.mapL (Option.elim' 1 P i) (Option.elim' 1 R j) (ξ l)) (ξ l) := by
  letI : CompleteSpace H := FiniteDimensional.complete ℂ H
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  let e := (stdOrthonormalBasis ℂ H).repr
  let f := (stdOrthonormalBasis ℂ K).repr
  let Q := fun i => e.conjStarAlgEquiv (P i)
  let S := fun j => f.conjStarAlgEquiv (R j)
  let η := fun l => TensorProduct.mapIsometry e.toLinearIsometry f.toLinearIsometry (ξ l)
  obtain ⟨hn, hm⟩ := tensor_unit_finrank_pos (ξ (Classical.arbitrary L)) (hξ _)
  refine ⟨Module.finrank ℂ H, Module.finrank ℂ K, hn, hm, Q, S, η, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mpr (hP i)).map e.conjStarAlgEquiv
  · intro j
    exact (ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.mpr (hR j)).map f.conjStarAlgEquiv
  · intro l
    exact ((TensorProduct.mapIsometry e.toLinearIsometry f.toLinearIsometry).norm_map (ξ l)).trans (hξ l)
  · intro i j l
    have he : Option.elim' 1 Q i = e.conjStarAlgEquiv (Option.elim' 1 P i) := by cases i <;> simp [Q]
    have hf : Option.elim' 1 S j = f.conjStarAlgEquiv (Option.elim' 1 R j) := by cases j <;> simp [S]
    rw [he, hf]
    exact tensor_conjugate_inner e f _ _ _

end SynchronousBinary.GrowthAnalysis
