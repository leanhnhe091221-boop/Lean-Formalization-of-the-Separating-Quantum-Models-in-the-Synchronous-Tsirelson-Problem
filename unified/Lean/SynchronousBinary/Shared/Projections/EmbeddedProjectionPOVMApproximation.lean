import SynchronousBinary.Matrix.Ultraproducts.MatrixUltraproductCornerPOVM
import SynchronousBinary.Shared.Projections.POVMProjectionBlocks

/-! Projection block moments are matrix POVM approximable when the coefficient
matrix algebra embeds, with a nonzero trace scale, in the actual matrix ultraproduct. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.MatrixAnalysis
open Filter Matrix
open scoped ComplexOrder

theorem matrixQuotient_embedded_projection_blocks_approximable {A B I : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (dims : ℕ → ℕ) (hd : ∀ n, 0 < dims n)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (τ : B →ₚ[ℂ] ℂ) (F : MatrixTracialQuotient dims (U : Filter ℕ) ≃⋆ₐ[ℂ] B)
    (hF : ∀ x, τ (F x)=matrixUltratrace dims hd U x)
    (σ : A →ₚ[ℂ] ℂ) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (ψ : Matrix I I A →⋆ₙₐ[ℂ] B) (c : ℝ) (hc : c≠0)
    (hψ : ∀ X, τ (ψ X)=(c:ℂ)*(∑ i, σ (X i i)))
    (G : Matrix I I A) (hG : IsStarProjection G) (hGt : (∑ i, σ (G i i))=1) :
    MatrixPOVMApproximable (fun i j => (σ (star (G i j)*G i j)).re) := by
  obtain ⟨C,hC,hCp,hCs,hCt,_⟩ := projection_blocks_corner_povm σ hσtr G hG hGt
  have ht : τ (ψ G)=(c:ℂ) := by rw [hψ,hGt,mul_one]
  have hne : ψ G≠0 := by
    intro hz
    have h := ht
    rw [hz,map_zero] at h
    exact hc (Complex.ofReal_eq_zero.mp h.symm)
  have hpos (i : I) : 0≤ψ (C i) := by
    let D := G*Matrix.single i i 1
    have hgram : D*star D=C i := by
      change (G*Matrix.single i i 1)*(G*Matrix.single i i 1)ᴴ=C i
      rw [hC,Matrix.conjTranspose_mul,Matrix.conjTranspose_single,star_one,
        show Gᴴ=G from hG.isSelfAdjoint]
      calc
        _ = G*(Matrix.single i i 1*Matrix.single i i 1)*G := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.single_mul_single_same,one_mul]
    rw [← hgram,map_mul,map_star]
    exact mul_star_self_nonneg _
  have hs : (∑ i, ψ (C i))=ψ G := by rw [← map_sum,hCs]
  have hsup (i : I) : ψ G*ψ (C i)*ψ G=ψ (C i) := by
    rw [← map_mul,← map_mul,(hCp i).2.1,(hCp i).2.2]
  have h := matrixQuotient_equiv_corner_povm_moments dims hd U hU τ F hF (ψ G)
    (hG.map ψ) hne (fun i => ψ (C i)) hpos hs hsup
  have hp (i j : I) : τ (ψ (C i)*ψ (C j))=(c:ℂ)*σ (star (G i j)*G i j) := by
    rw [← map_mul,hψ,hCt]
  simpa only [hp,ht,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    mul_div_cancel_left₀ _ hc] using h

end SynchronousBinary.MatrixAnalysis
