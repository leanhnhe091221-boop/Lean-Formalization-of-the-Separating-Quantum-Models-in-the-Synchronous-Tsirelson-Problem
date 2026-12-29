import SynchronousBinary.Tsirelson.SplitTransfer

/-! Exact elimination with operator coefficients and the transfer rule (5.2). -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix MatrixAnalysis Filter

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {τ : A →ₗ[ℂ] ℂ}

omit [Fintype ι] in
theorem combine_sa (M : Matrix ι κ ℝ) {Y : κ → A} (hY : ∀ i, IsSelfAdjoint (Y i))
    (i : ι) : IsSelfAdjoint (combine M Y i) := by
  change star _ = _
  simp [combine, star_sum, star_smul, fun j => (hY j).star_eq]

section
omit [StarRing A] [StarModule ℂ A]

theorem bil_swap (ht : ∀ a b, τ (a*b) = τ (b*a)) (M : Matrix ι κ ℝ) (X : ι → A) (Y : κ → A) :
    bil τ M X Y = bil τ Mᵀ Y X := by
  unfold bil
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    rw [transpose_apply, ht]

theorem bil_add_left (M : Matrix ι κ ℝ) (X X' : ι → A) (Y : κ → A) :
    bil τ M (X+X') Y = bil τ M X Y + bil τ M X' Y := by
  simp [bil, add_mul, mul_add, Finset.sum_add_distrib]

theorem bil_add_right (M : Matrix ι κ ℝ) (X : ι → A) (Y Y' : κ → A) :
    bil τ M X (Y+Y') = bil τ M X Y + bil τ M X Y' := by
  simp [bil, mul_add, Finset.sum_add_distrib]

theorem score_add_coeff (M N : Matrix ι ι ℝ) (X : ι → A) :
    score τ (M + N) X = score τ M X + score τ N X := by
  simp [score, bil, add_mul, Finset.sum_add_distrib]

theorem score_sub_coeff (M N : Matrix ι ι ℝ) (X : ι → A) :
    score τ (M - N) X = score τ M X - score τ N X := by
  simp [score, bil, sub_mul, Finset.sum_sub_distrib]

theorem bil_right (M : Matrix ι κ ℝ) (N : Matrix κ μ ℝ) (X : ι → A) (Y : μ → A) :
    bil τ M X (combine N Y) = bil τ (M*N) X Y := by
  unfold bil
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [combine,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,
    Complex.re_sum,Complex.re_ofReal_mul,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem bil_left (M : Matrix ι κ ℝ) (N : Matrix ι μ ℝ) (X : μ → A) (Y : κ → A) :
    bil τ M (combine N X) Y = bil τ (Nᵀ*M) X Y := by
  unfold bil
  simp only [combine,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,
    Complex.re_sum,Complex.re_ofReal_mul,Matrix.mul_apply,Finset.mul_sum,transpose_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem score_combine (M : Matrix ι ι ℝ) (N : Matrix ι κ ℝ) (Y : κ → A) :
    score τ M (combine N Y) = score τ (Nᵀ*M*N) Y := by
  rw [score,bil_left,bil_right,score]

theorem score_block (ht : ∀ a b, τ (a*b) = τ (b*a))
    (B : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (D : Matrix κ κ ℝ) (X : ι → A) (Y : κ → A) :
    score τ (fromBlocks B C Cᵀ D) (Sum.elim X Y) =
      score τ B X + 2 * bil τ C X Y + score τ D Y := by
  have hcross := bil_swap ht C X Y
  simp only [score,bil,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,fromBlocks_apply₁₁,
    fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Finset.sum_add_distrib] at *
  linarith

theorem score_square (ht : ∀ a b, τ (a*b) = τ (b*a)) [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hb : B.PosDef) (C : Matrix ι κ ℝ) (D : Matrix κ κ ℝ)
    (X : ι → A) (Y : κ → A) :
    score τ (fromBlocks B C Cᵀ D) (Sum.elim X Y) =
      score τ B (X + combine (B⁻¹ * C) Y) + score τ (D - Cᵀ * B⁻¹ * C) Y := by
  have hleft : (B⁻¹ * C)ᵀ * B = Cᵀ := by
    have hs := hb.isHermitian.inv.eq
    rw [conjTranspose_eq_transpose_of_trivial] at hs
    rw [transpose_mul, hs, nonsing_inv_mul_cancel_right _
      _ ((isUnit_iff_isUnit_det _).mp hb.isUnit)]
  have hright : B * (B⁻¹ * C) = C :=
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hb.isUnit)
  rw [score_block ht,score_sub_coeff]
  unfold score
  rw [bil_add_left,bil_add_right,
      bil_add_right, bil_left, bil_left, hleft, bil_right, hright, bil_right,
      ← Matrix.mul_assoc, ← bil_swap ht C]
  ring

end

omit [StarRing A] [StarModule ℂ A] in
theorem score_diag [DecidableEq ι] (d : ι → ℝ) (X : ι → A) :
    score τ (diagonal d) X = ∑ i, d i * (τ ((X i)^2)).re := by
  simp [score,bil,diagonal_apply,ite_mul,sq]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem score_pos {M : Matrix ι ι ℝ} (hm : M.PosSemidef)
    (hpos : ∀ a, 0 ≤ (τ (star a * a)).re)
    {X : ι → A} (hx : ∀ i, IsSelfAdjoint (X i)) : 0 ≤ score τ M X := by
  classical
  obtain ⟨N,hN⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  rw [Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at hN
  rw [hN, ← Matrix.mul_one Nᵀ, ← score_combine]
  have h1 : (1 : Matrix ι ι ℝ) = diagonal (fun _ => 1) := by simp
  rw [h1,score_diag]
  apply Finset.sum_nonneg
  intro i _
  rw [one_mul,sq]
  simpa only [(combine_sa N hx i).star_eq] using hpos (combine N X i)

theorem Transfer.schur [DecidableEq ι] {B : Matrix ι ι ℝ} (hb : B.PosDef)
    {C : Matrix ι κ ℝ} {D : Matrix κ κ ℝ}
    (ht : ∀ a b, τ (a*b) = τ (b*a)) (h : Transfer τ (fromBlocks B C Cᵀ D)) :
    Transfer τ (D - Cᵀ * B⁻¹ * C) := by
  intro Y hY
  let X := combine (B⁻¹ * C) Y
  have hxy : ∀ i, IsSelfAdjoint (Sum.elim (-X) Y i) := by
    rintro (i | j)
    · exact (combine_sa _ hY i).neg
    · exact hY j
  obtain ⟨d,hd,Z,hZ,hl,hcost⟩ := h _ hxy
  refine ⟨d,hd,Z ∘ Sum.inr,fun i => hZ (.inr i),fun i k => hl (.inr i) k,?_⟩
  let σ := matrixUltratraceLinear d hd (hyperfilter ℕ)
  have hc : ∀ a b, σ (a*b) = σ (b*a) := matrixUltratrace_mul_comm d hd (hyperfilter ℕ)
  have hp : ∀ a, 0 ≤ (σ (star a*a)).re := matrixUltratrace_gram_nonneg d hd (hyperfilter ℕ)
  have h0 : score τ B (0 : ι → A) = 0 := by simp [score,bil]
  rw [score_square ht hb,show -X + combine (B⁻¹*C) Y = 0 from neg_add_cancel X,
    h0,zero_add, ← Sum.elim_comp_inl_inr Z, score_square hc hb] at hcost
  refine le_trans (le_add_of_nonneg_left ?_) hcost
  exact score_pos hb.posSemidef hp fun i =>
    (hZ (.inl i)).add (combine_sa _ (fun j => hZ (.inr j)) i)

end SynchronousBinary.Tsirelson.Split
