import SynchronousBinary.Eight.EightProjectionPOVMEncoding
import SynchronousBinary.Eight.EightPOVMSeparation
import SynchronousBinary.Shared.Projections.POVMMomentReindex

/-! The eight-projection compression theorem. A nonapproximable finite
projection family yields eight actual projections over the original algebra,
with the normalized trace on an even finite matrix amplification. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace SynchronousBinary
open Matrix MatrixAnalysis HilbertMatrix MatrixSpectral IntervalWord
open scoped ComplexOrder CStarAlgebra

theorem eight_projection_compression {h : ℕ} (hh : 0<h)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hτ : τ 1=1) (htr : ∀ a b, τ (a*b)=τ (b*a))
    (P : Fin h → N.toStarSubalgebra) (hP : ∀ i, IsStarProjection (P i))
    (hnot : ¬MatrixApproximable (fun i j => (τ (P i*P j)).re)) :
    ∃ k : ℕ, 0<k ∧ ∃ X : Fin 8 → Matrix (Fin (2*k)) (Fin (2*k)) N.toStarSubalgebra,
      (∀ i, IsStarProjection (X i)) ∧
      ¬MatrixApproximable (fun i j => (1/(2*k:ℂ)*(∑ r, τ ((X i*X j) r r))).re) := by
  classical
  let : NeZero h := ⟨Nat.ne_of_gt hh⟩
  let J := Fin h × Bool
  let m := Fintype.card J
  have hm : 0<m := Fintype.card_pos_iff.mpr inferInstance
  let e : Fin m ≃ J := (Fintype.equivFin J).symm
  let T₀ := binaryProjectionEffects P (Fintype.card (Fin h):ℝ)⁻¹
  let T (i : Fin m) := T₀ (e i)
  obtain ⟨hT₀,hs₀,hn₀,_⟩ := associated_povm_strict_separation τ hτ htr P hP hnot
  have hT (i : Fin m) : 0≤T i := hT₀ (e i)
  have hs : (∑ i, T i)=1 := by
    change (∑ i, T₀ (e i))=1
    rw [e.sum_comp]
    exact hs₀
  have hn : ¬MatrixPOVMApproximable (fun i j => (τ (T i*T j)).re) := by
    intro ha
    have he := matrixPOVMApproximable_reindex e.symm _ ha
    apply hn₀
    simpa only [T,e.apply_symm_apply] using he
  obtain ⟨S,p,R,t,hX,hnX⟩ := nonapproximable_povm_eight_encoding hm N τ hτ htr T hT hs hn
  let k := (word m S p R).length
  have hk : 0<k := lt_of_le_of_lt (Nat.zero_le _) (start_lt S p R ⟨0,hm⟩)
  let I := Cycle S p R ⊕ Cycle S p R
  have hc : Fintype.card I=2*k := by
    change Fintype.card (Cycle S p R ⊕ Cycle S p R)=2*(word m S p R).length
    rw [Fintype.card_sum,Fintype.card_fin,cycle_length hm S p R]
    omega
  let f : Fin (2*k) ≃ I := ((Fintype.equivFin I).trans (finCongr hc)).symm
  let Φ := amplificationEquiv (I := I) N
  let Y := cycleEight hm S p R N (povmBlockProjection T) t
  let B (i : Fin 8) : Matrix I I N.toStarSubalgebra := Φ.symm (Y i)
  let X (i : Fin 8) := (B i).submatrix f f
  have hB (i : Fin 8) : IsStarProjection (B i) := (hX i).map Φ.symm
  refine ⟨k,hk,X,?_,?_⟩
  · intro i
    constructor
    · change (B i).submatrix f f*(B i).submatrix f f=(B i).submatrix f f
      rw [Matrix.submatrix_mul_equiv,(hB i).isIdempotentElem.eq]
    · change ((B i).submatrix f f)ᴴ=(B i).submatrix f f
      rw [Matrix.conjTranspose_submatrix,show (B i)ᴴ=B i from (hB i).isSelfAdjoint]
  · intro ha
    apply hnX
    have he (i j : Fin 8) : (∑ r, τ ((X i*X j) r r))=
        representedTrace Φ τ (Y i*Y j) := by
      change (∑ r, τ (((B i).submatrix f f*(B j).submatrix f f) r r))=_
      rw [Matrix.submatrix_mul_equiv]
      change (∑ r, τ ((B i*B j) (f r) (f r)))=_
      rw [f.sum_comp (fun r : I => τ ((B i*B j) r r)),representedTrace_apply,map_mul]
    simpa only [he] using ha

end SynchronousBinary
