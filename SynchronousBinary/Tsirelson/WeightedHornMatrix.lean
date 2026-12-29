import SynchronousBinary.Tsirelson.WeightedHornFrame

/-! Exact finite matrices for a finite factor which is not diffuse. The
coordinates are obtained directly by taking the trace in a minimal corner. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Weighted.Horn
open VonNeumannOrder VonNeumannFactor VonNeumannProjection MatrixAnalysis
open scoped ComplexOrder CStarAlgebra Matrix.Norms.L2Operator
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (N : VonNeumannAlgebra H) (τ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
local notation "A" => N.toStarSubalgebra

theorem atomic_matrix (hfac : IsFactor N) (hτ : τ 1 = 1) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (hf : ∀ x, τ (star x*x) = 0 → x = 0) (h : ¬ Diffuse N) :
    ∃ (n : ℕ) (_ : 0 < n) (F : A →⋆ₐ[ℂ] CMatrix n),
      ∀ a, normalizedTrace (F a) = τ a := by
  unfold Diffuse at h
  push Not at h
  obtain ⟨P,hp,hp0,hmin⟩ := h
  have hP : Atom N P := ⟨hp,hp0,hmin⟩
  obtain ⟨n,W,hw,hg,hs⟩ := atom_frame N τ hfac ht hf hP
  have ht' (a : A) : τ a = ∑ i, τ (star (W i) * a * W i) :=
    MatrixFrame.trace_coordinates τ.toLinearMap.toAddMonoidHom ht W hs a
  have hp' : (n:ℂ) * τ P = 1 := by
    have he := ht' 1
    simpa only [hτ,mul_one,hg,ite_true,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] using he.symm
  have hn : (n:ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hp'
  have hw' (i : Fin n) : P * star (W i) = star (W i) := by
    simpa only [star_mul,hp.isSelfAdjoint.star_eq] using congrArg star (hw i)
  let T := fun (a : A) (i j : Fin n) => star (W i) * a * W j
  let F : A → CMatrix n := fun a i j => (n:ℂ) * τ (T a i j)
  have hc (a : A) (i j : Fin n) : T a i j = F a i j • P := by
    have hl : P * T a i j = T a i j := by unfold T; rw [← mul_assoc,← mul_assoc,hw']
    have hr : T a i j * P = T a i j := by unfold T; rw [mul_assoc,hw]
    apply (atom_corner_scalar N τ hf hP hl hr).trans
    have he : τ P = (n:ℂ)⁻¹ := eq_inv_of_mul_eq_one_right hp'
    unfold F
    rw [he,div_inv_eq_mul,mul_comm (τ _)]
  have h1 : F 1 = 1 := by
    ext i j
    change (n:ℂ) * τ (star (W i) * 1 * W j) = _
    rw [mul_one,hg,Matrix.one_apply]
    split <;> simp [hp']
  have hsmul (c : ℂ) (a : A) : F (c • a) = c • F a := by
    ext i j
    change (n:ℂ) * τ (star (W i) * (c • a) * W j) = c * ((n:ℂ) * τ (star (W i) * a * W j))
    rw [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,mul_left_comm]
  let Φ : A →⋆ₐ[ℂ] CMatrix n :=
    { toFun := F
      map_one' := h1
      map_zero' := by ext i j; simp [F,T]
      map_add' := by intro a b; ext i j; simp [F,T,mul_add,add_mul]
      map_mul' := by
        intro a b
        ext i j
        change (n:ℂ) * τ (star (W i) * (a*b) * W j) = _
        rw [MatrixFrame.coordinate_mul W hs, map_sum, Finset.mul_sum, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        change (n:ℂ) * τ (T a i k * T b k j) = F a i k * F b k j
        have hl : P * T b k j = T b k j := by unfold T; rw [← mul_assoc,← mul_assoc,hw']
        rw [hc a i k,smul_mul_assoc,hl,map_smul,smul_eq_mul,mul_left_comm]
      commutes' := by
        intro c
        rw [Algebra.algebraMap_eq_smul_one,hsmul,h1,Algebra.algebraMap_eq_smul_one]
      map_star' := by
        intro a
        ext i j
        change (n:ℂ) * τ (star (W i) * star a * W j) =
          star ((n:ℂ) * τ (star (W j) * a * W i))
        rw [star_mul,star_natCast,← map_star,star_mul,star_mul,star_star]
        rw [mul_assoc,mul_comm (n:ℂ)] }
  refine ⟨n,Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hn),Φ,fun a => ?_⟩
  change (∑ i, (n:ℂ) * τ (star (W i) * a * W i)) / (n:ℂ) = τ a
  rw [← Finset.mul_sum,← ht',mul_div_cancel_left₀ _ hn]

theorem atomic_data (hfac : IsFactor N) (hτ : τ 1 = 1) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (hf : ∀ x, τ (star x*x) = 0 → x = 0) (h : ¬ Diffuse N)
    {X Y : A} (hx : IsSelfAdjoint X) (hy : IsSelfAdjoint Y)
    {K : ℝ} (hX : ‖X‖ ≤ K) (hY : ‖Y‖ ≤ K) : data τ X Y ∈ trials K := by
  obtain ⟨n,hn,F,he⟩ := atomic_matrix N τ hfac hτ ht hf h
  refine ⟨n,hn,F X,F Y,hx.map F,hy.map F,
    (NonUnitalStarAlgHom.norm_apply_le F _).trans hX,
    (NonUnitalStarAlgHom.norm_apply_le F _).trans hY,?_⟩
  funext i k
  have eq : ![F X,F Y,F X + F Y] i = F (![X,Y,X+Y] i) := by
    fin_cases i
    · rfl
    · rfl
    · exact (map_add F X Y).symm
  unfold data
  rw [eq,← map_pow F,he]

end SynchronousBinary.Tsirelson.Weighted.Horn
