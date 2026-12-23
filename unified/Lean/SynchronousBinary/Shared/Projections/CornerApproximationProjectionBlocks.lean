import SynchronousBinary.Eight.Clocks.ClockProjectionPOVMApproximation

/-! Complete actual-ultrapower corner, replacement and comparison proofs. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.MatrixAnalysis
open Filter Matrix
open scoped ComplexOrder
theorem corner_approximable_embedded_projection_blocks {A B I : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Fintype I] [DecidableEq I] [Nonempty I]
    (τ : B →ₚ[ℂ] ℂ)
    (hcorner : ∀ (E : B), IsStarProjection E → E≠0 → ∀ T : I → B,
      (∀ i, 0≤T i) → (∑ i, T i=E) → (∀ i, E*T i*E=T i) →
      MatrixPOVMApproximable (fun i j => (τ (T i*T j)).re/(τ E).re))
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
  have h := hcorner (ψ G)
    (hG.map ψ) hne (fun i => ψ (C i)) hpos hs hsup
  have hp (i j : I) : τ (ψ (C i)*ψ (C j))=(c:ℂ)*σ (star (G i j)*G i j) := by
    rw [← map_mul,hψ,hCt]
  simpa only [hp,ht,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    mul_div_cancel_left₀ _ hc] using h

theorem corner_approximable_clock_projection_blocks {A B I J : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    (τ : B →ₚ[ℂ] ℂ)
    (hcorner : ∀ (E : B), IsStarProjection E → E≠0 → ∀ T : J → B,
      (∀ i, 0≤T i) → (∑ i, T i=E) → (∀ i, E*T i*E=T i) →
      MatrixPOVMApproximable (fun i j => (τ (T i*T j)).re/(τ E).re))
    (σ : A →ₚ[ℂ] ℂ) (hσtr : ∀ a b, σ (a*b)=σ (b*a))
    (Φ : B ≃⋆ₐ[ℂ] Matrix (I ⊕ I) (I ⊕ I) A) (d : ℝ) (hdne : d≠0)
    (hΦ : ∀ a, (∑ i, σ (Φ a i i))=(d:ℂ)*τ a)
    (p : I → J) (hp : Function.Surjective p) (x : I → ℝ)
    (hx : ∀ i, 0≤x i) (hx1 : ∀ i, x i≤1)
    (G : Matrix J J A) (hG : IsStarProjection G) (hGt : (∑ i, σ (G i i))=1) :
    MatrixPOVMApproximable (fun i j => (σ (star (G i j)*G i j)).re) := by
  let ψ := Φ.symm.toNonUnitalStarAlgHom.comp (ClockPartition.compressionHom (A := A) p hp x hx hx1)
  have hψ (X : Matrix J J A) : τ (ψ X)=((d⁻¹:ℝ):ℂ)*(∑ i, σ (X i i)) := by
    have h := hΦ (ψ X)
    change (∑ i, σ (Φ (Φ.symm (ClockPartition.compression p x X)) i i))=(d:ℂ)*τ (ψ X) at h
    rw [Φ.apply_symm_apply,ClockPartition.compression_trace p hp x hx hx1 σ hσtr] at h
    rw [Complex.ofReal_inv,h,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hdne)]
  exact corner_approximable_embedded_projection_blocks τ hcorner σ hσtr
    ψ d⁻¹ (inv_ne_zero hdne) hψ G hG hGt

end SynchronousBinary.MatrixAnalysis
