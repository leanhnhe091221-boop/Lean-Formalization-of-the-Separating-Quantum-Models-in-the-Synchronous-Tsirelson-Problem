import SynchronousBinary.Tsirelson.BinarySum

/-! Convexity for arbitrary finite tensor strategies, hence for their closure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct ComplexOrder InnerProductSpace
variable {ι : Type}
namespace SumStrategy
variable {H K L M : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M]

def mixture (s t : ℝ) (x : H ⊗[ℂ] L) (y : K ⊗[ℂ] M) : Pair H K ⊗[ℂ] Pair L M :=
  (Real.sqrt s : ℂ) • diag₁ x + (Real.sqrt t : ℂ) • diag₂ y

lemma iso_pairing {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (A : H →ₗᵢ[ℂ] L) (B : K →ₗᵢ[ℂ] L)
    (h : ∀ x y, inner ℂ (A x) (B y) = 0) (x x' : H) (y y' : K) :
    (inner ℂ ((Real.sqrt s : ℂ) • A x + (Real.sqrt t : ℂ) • B y)
      ((Real.sqrt s : ℂ) • A x' + (Real.sqrt t : ℂ) • B y')).re =
      s * (inner ℂ x x').re + t * (inner ℂ y y').re := by
  have swap : inner ℂ (B y) (A x') = 0 := by
    rw [← inner_conj_symm (𝕜 := ℂ),h,map_zero]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,h,swap,
    LinearIsometry.inner_map_map,Complex.conj_ofReal,mul_zero,add_zero,zero_add,
    Complex.add_re,Complex.re_ofReal_mul,← mul_assoc,← pow_two,← Complex.ofReal_pow,Real.sq_sqrt hs,Real.sq_sqrt ht]

lemma pairing {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (x x' : H ⊗[ℂ] L) (y y' : K ⊗[ℂ] M) :
    (inner ℂ (mixture s t x y) (mixture s t x' y')).re =
      s * (inner ℂ x x').re + t * (inner ℂ y y').re := by
  exact iso_pairing hs ht (diag₁ (H := H) (K := K) (L := L) (M := M))
    (diag₂ (H := H) (K := K) (L := L) (M := M)) (fun x y => orth x y) x x' y y'


lemma unit {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1)
    {x : H ⊗[ℂ] L} {y : K ⊗[ℂ] M} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖mixture s t x y‖ = 1 := by
  have h := pairing hs ht x x y y
  have hn {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (z : G) :
      (inner ℂ z z).re = ‖z‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
  have eq : ‖mixture s t x y‖^2 = s*‖x‖^2 + t*‖y‖^2 :=
    (hn _).symm.trans (h.trans (congrArg₂ (· + ·)
      (congrArg (s * ·) (hn x)) (congrArg (t * ·) (hn y))))
  rw [hx,hy,one_pow,mul_one,mul_one,hst] at eq
  nlinarith [norm_nonneg (mixture s t x y)]

lemma apply_mixture (P : H →L[ℂ] H) (R : K →L[ℂ] K) (S : L →L[ℂ] L) (T : M →L[ℂ] M)
    (a b : Bool) (s t : ℝ) (x : H ⊗[ℂ] L) (y : K ⊗[ℂ] M) :
    TensorProduct.mapL (outcome (block P R) a) (outcome (block S T) b) (mixture s t x y) =
      mixture s t (TensorProduct.mapL (outcome P a) (outcome S b) x)
        (TensorProduct.mapL (outcome R a) (outcome T b) y) := by
  rw [mixture,map_add,map_smul,map_smul,apply_left,apply_right]
  rfl

end SumStrategy

open SumStrategy

theorem q_convex : Convex ℝ (Q ι) := by
  rintro _ ⟨d,e,_,_,A,B,x,hA,hB,hx,rfl⟩ _ ⟨k,l,_,_,C,D,y,hC,hD,hy,rfl⟩ s t hs ht hst
  let E i := block (A i) (C i)
  let F j := block (B j) (D j)
  have h := finiteTensorRealizable_of_strategy E F (mixture s t x y)
    (fun i => block_proj (hA i) (hC i)) (fun j => block_proj (hB j) (hD j))
    (unit hs ht hst hx hy)
  change FiniteTensorRealizable _
  convert h using 1
  funext i j a b
  simp only [E,F,apply_mixture,pairing hs ht,tensorTable,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem qa_convex : Convex ℝ (Qa ι) := q_convex.closure

theorem q_nonempty : (Q ι).Nonempty := by
  let A : ι → ℂ →L[ℂ] ℂ := fun _ => 0
  exact ⟨_,finiteTensorRealizable_of_strategy A A ((1:ℂ) ⊗ₜ[ℂ] (1:ℂ))
    (fun _ => IsStarProjection.zero _) (fun _ => IsStarProjection.zero _)
    (by simp [TensorProduct.norm_tmul])⟩

theorem qa_nonempty : (Qa ι).Nonempty := q_nonempty.closure

end SynchronousBinary.Tsirelson.Binary
