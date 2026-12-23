import SynchronousBinary.Matrix.Projections.MatrixFrameEquiv
import SynchronousBinary.Eight.Clocks.ClockScalarPlanes

/-! Permuted scalar columns in the actual matrix frame have exactly the paper's plane
matrices as their coordinates, including off-diagonal entries. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.MatrixFrame
open ProjectionCorner
variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable [Fintype I] [DecidableEq I]

theorem frame_permuted_scalar_columns (L : A) (hL : IsStarProjection L) (W : I ⊕ I → A)
    (hgram : ∀ i j, star (W i)*W j=if i=j then L else 0)
    (Φ : A ≃⋆ₐ[ℂ] Matrix (I ⊕ I) (I ⊕ I) (Corner L hL))
    (hΦ : ∀ a i j, (Φ a i j:A)=star (W i)*a*W j) (π : I ≃ I) (a b : I → ℂ) :
    Φ (∑ i, (a i • W (.inl (π i))+b i • W (.inr i))*star (a i • W (.inl (π i))+b i • W (.inr i)))=
      fun i j => ClockScalar.plane π
        (fun k => a k*star (a k)) (fun k => a k*star (b k))
        (fun k => b k*star (a k)) (fun k => b k*star (b k)) i j • (1:Corner L hL) := by
  have he (i j : I ⊕ I) (k : I) :
      star (W i)*((a k • W (.inl (π k))+b k • W (.inr k))*
        star (a k • W (.inl (π k))+b k • W (.inr k)))*W j=
      (a k • (star (W i)*W (.inl (π k)))+b k • (star (W i)*W (.inr k)))*
        (star (a k) • (star (W (.inl (π k)))*W j)+star (b k) • (star (W (.inr k))*W j)) := by
    simp only [star_add,star_smul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]
  ext i j
  rw [hΦ]
  simp only [corner_coe_smul,corner_coe_one,Finset.mul_sum,Finset.sum_mul,he]
  rcases i with i|i <;> rcases j with j|j
  all_goals simp [hgram,ClockScalar.plane,smul_mul_smul_comm,hL.isIdempotentElem.eq,
    ←π.eq_symm_apply,←π.symm_apply_eq,smul_smul,mul_comm]
  all_goals split_ifs <;> simp_all only [Equiv.apply_symm_apply,Equiv.symm_apply_apply]

theorem frame_permuted_clock_pair (L : A) (hL : IsStarProjection L) (W : I ⊕ I → A)
    (hgram : ∀ i j, star (W i)*W j=if i=j then L else 0)
    (Φ : A ≃⋆ₐ[ℂ] Matrix (I ⊕ I) (I ⊕ I) (Corner L hL))
    (hΦ : ∀ a i j, (Φ a i j:A)=star (W i)*a*W j) (x : I → ℝ) (π : I ≃ I) :
    Φ (∑ i, (ClockScalar.c (x i) • W (.inl (π i))+ClockScalar.s (x i) • W (.inr i))*
      star (ClockScalar.c (x i) • W (.inl (π i))+ClockScalar.s (x i) • W (.inr i)))=
      (fun i j => ClockScalar.p x π i j • (1:Corner L hL)) ∧
    Φ (∑ i, (ClockScalar.s (x i) • W (.inl (π i))+ClockScalar.c (x i) • W (.inr i))*
      star (ClockScalar.s (x i) • W (.inl (π i))+ClockScalar.c (x i) • W (.inr i)))=
      (fun i j => ClockScalar.q x π i j • (1:Corner L hL)) := by
  constructor
  · simpa only [ClockScalar.star_c,ClockScalar.star_s,ClockScalar.p,pow_two,mul_comm] using
      frame_permuted_scalar_columns L hL W hgram Φ hΦ π
        (fun i => ClockScalar.c (x i)) (fun i => ClockScalar.s (x i))
  · simpa only [ClockScalar.star_c,ClockScalar.star_s,ClockScalar.q,pow_two,mul_comm] using
      frame_permuted_scalar_columns L hL W hgram Φ hΦ π
        (fun i => ClockScalar.s (x i)) (fun i => ClockScalar.c (x i))


theorem frame_shifted_clock_pair (L : A) (hL : IsStarProjection L) (W : I ⊕ I → A)
    (hgram : ∀ i j, star (W i)*W j=if i=j then L else 0)
    (Φ : A ≃⋆ₐ[ℂ] Matrix (I ⊕ I) (I ⊕ I) (Corner L hL))
    (hΦ : ∀ a i j, (Φ a i j:A)=star (W i)*a*W j) (x : I → ℝ) (δ : I ≃ I) :
    Φ (∑ i, (ClockScalar.c (x (δ i)) • W (.inl i)+ClockScalar.s (x (δ i)) • W (.inr (δ i)))*
      star (ClockScalar.c (x (δ i)) • W (.inl i)+ClockScalar.s (x (δ i)) • W (.inr (δ i))))=
      (fun i j => ClockScalar.p x δ.symm i j • (1:Corner L hL)) ∧
    Φ (∑ i, (ClockScalar.s (x (δ i)) • W (.inl i)+ClockScalar.c (x (δ i)) • W (.inr (δ i)))*
      star (ClockScalar.s (x (δ i)) • W (.inl i)+ClockScalar.c (x (δ i)) • W (.inr (δ i))))=
      (fun i j => ClockScalar.q x δ.symm i j • (1:Corner L hL)) := by
  have hs (a b : I → ℂ) :
      (∑ i, (a (δ i) • W (.inl i)+b (δ i) • W (.inr (δ i)))*
        star (a (δ i) • W (.inl i)+b (δ i) • W (.inr (δ i))))=
      ∑ j, (a j • W (.inl (δ.symm j))+b j • W (.inr j))*
        star (a j • W (.inl (δ.symm j))+b j • W (.inr j)) := by
    simpa only [Equiv.symm_apply_apply] using δ.sum_comp (fun j =>
      (a j • W (.inl (δ.symm j))+b j • W (.inr j))*
        star (a j • W (.inl (δ.symm j))+b j • W (.inr j)))
  rw [hs (fun i => ClockScalar.c (x i)) (fun i => ClockScalar.s (x i)),
    hs (fun i => ClockScalar.s (x i)) (fun i => ClockScalar.c (x i))]
  exact frame_permuted_clock_pair L hL W hgram Φ hΦ x δ.symm

end SynchronousBinary.MatrixFrame
