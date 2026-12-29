import SynchronousBinary.Tsirelson.SplitMinor

/-! §5.2. Passage from the doubled score to (5.1), for arbitrary
self-adjoint operators and an actual matrix-limit comparison. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split.Cycle
open Matrix MatrixAnalysis Filter Weighted

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {τ : A →ₗ[ℂ] ℂ}

def scaleVec (t : ℝ) : Fin 5 → ℝ := ![t,1,-1,-φ^2,φ^2]

theorem scale_nonzero {t : ℝ} (ht : 0 < t) (i : Fin 5) : scaleVec t i ≠ 0 := by
  have hφ : φ ≠ 0 := by linarith [φ_large]
  fin_cases i <;> simp [scaleVec,ht.ne',hφ]

def diagPart (τ : A →ₗ[ℂ] ℂ) (t : ℝ) (X : Fin 5 → A) : ℝ :=
    (3-3*φ)*t^2*(τ (X 0 ^ 2)).re +
    (φ-1)*((τ (X 1 ^ 2)).re + (τ (X 2 ^ 2)).re) +
    (3*φ+1)*((τ (X 3 ^ 2)).re + (τ (X 4 ^ 2)).re)

private theorem five {α : Type*} (X : Fin 5 → α) : X = ![X 0,X 1,X 2,X 3,X 4] := by
  funext i
  fin_cases i <;> rfl

omit [StarRing A] [StarModule ℂ A] in
private theorem pair_expansion (ht : ∀ a b, τ (a*b) = τ (b*a))
    (t : ℝ) (X : Fin 5 → A) :
    PairScore τ t X =
      (τ (X 3^2)).re + (τ (X 1^2)).re + t^2 * (τ (X 0^2)).re -
      2*(τ (X 1*X 3)).re - 2*t*(τ (X 0*X 3)).re + 2*t*(τ (X 0*X 1)).re +
      ((τ (X 4^2)).re + (τ (X 2^2)).re + t^2 * (τ (X 0^2)).re -
      2*(τ (X 2*X 4)).re + 2*t*(τ (X 0*X 4)).re - 2*t*(τ (X 0*X 2)).re) -
      2*(φ⁻¹)^3*(τ (X 1 * X 2)).re := by
  simp only [PairScore,sq,sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    map_add,map_sub,map_smul,smul_eq_mul,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,ht]
  ring

omit [StarRing A] [StarModule ℂ A] in
private theorem scale_formula (τ : A →ₗ[ℂ] ℂ) (a : Fin 5 → ℝ) (X : Fin 5 → A) :
    score τ L (scale a X) = ∑ i, ∑ j, L i j * (a j * (a i * (τ (X i*X j)).re)) := by
  simp only [score,bil,scale,smul_mul_assoc,mul_smul_comm,map_smul,
    smul_eq_mul,Complex.re_ofReal_mul]

set_option maxHeartbeats 2000000 in
omit [StarRing A] [StarModule ℂ A] in
theorem operator_score (ht : ∀ a b, τ (a*b) = τ (b*a))
    (t : ℝ) (X : Fin 5 → A) :
    score τ schur (scale (scaleVec t) X) / φ = PairScore τ t X + diagPart τ t X := by
  rw [pair_expansion ht,schur_explicit,φ_inv_cube,div_eq_iff (by linarith [φ_large] : φ ≠ 0)]
  rw [scale_formula,five X]
  simp [scaleVec,L,Fin.sum_univ_succ,diagPart,sq,
    cons_val_two,cons_val_three,cons_val_four,ht]
  ring_nf
  simp only [φ_sq,φ_cube,φ_five]
  ring

theorem pair_transfer (ht : ∀ a b, τ (a*b) = τ (b*a))
    (h : Transfer τ (S M 1 x y)) {t : ℝ} (hpos : 0 < t) : PairTransfers τ t := by
  intro X hX
  let a := scaleVec t
  let b (i : Fin 5) := (a i)⁻¹
  have ha (i : Fin 5) : a i ≠ 0 := scale_nonzero hpos i
  obtain ⟨d,hd,Z,hZ,hl,hc⟩ := schur_transfer ht h (scale a X) (scale_sa _ hX)
  let σ := matrixUltratraceLinear d hd (hyperfilter ℕ)
  let Y := scale b Z
  have hs : ∀ u v, σ (u*v) = σ (v*u) := matrixUltratrace_mul_comm d hd (hyperfilter ℕ)
  have hlaw (i : Fin 5) (k : ℕ) : (σ (Y i ^ k)).re = (τ (X i ^ k)).re := by
    have hz : (σ (Z i ^ k)).re = (τ (scale a X i ^ k)).re := hl i k
    rw [show Y = scale b Z from rfl,scale_moment,hz,scale_moment, ← mul_assoc, ← mul_pow,
      show b i * a i = 1 from inv_mul_cancel₀ (ha i), one_pow, one_mul]
  have hy : scale (scaleVec t) Y = Z := by
    funext i
    change (a i : ℂ) • ((b i : ℂ) • Z i) = Z i
    rw [smul_smul, ← Complex.ofReal_mul,show a i * b i = 1 from mul_inv_cancel₀ (ha i),
      Complex.ofReal_one,one_smul]
  refine ⟨d,hd,Y,scale_sa _ hZ,hlaw,?_⟩
  have hdg : diagPart σ t Y = diagPart τ t X := by simp only [diagPart,hlaw]
  have hle := div_le_div_of_nonneg_right hc (by linarith [φ_large] : 0 ≤ φ)
  rw [← hy,operator_score hs,operator_score ht,hdg] at hle
  exact le_of_add_le_add_right hle

omit [StarRing A] [StarModule ℂ A] in
theorem cycle_score (ht : ∀ a b, τ (a*b) = τ (b*a)) (X : Fin 5 → A) :
    score τ M X = φ * (∑ i, (τ (X i ^ 2)).re) +
      2 * cost τ (fun _ => 1) X := by
  have hM (i j : Fin 5) : M i j = (if i = j then φ else 0) +
      ((if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0)) := by
    rw [M_apply]
    have hn : ¬(j = i + 1 ∧ i = j + 1) := by
      fin_cases i <;> fin_cases j <;> decide
    by_cases he : j = i + 1
    · simp [he, show i ≠ i+1+1 by intro hh; exact hn ⟨he,by rw [he]; exact hh⟩]
    · simp [he]
  simp only [score,bil,hM, add_mul,ite_mul, zero_mul, one_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i = j+1 then (τ (X i * X j)).re else 0)]
  simp [cost,Finset.mul_sum,sq,ht,two_mul,Finset.sum_add_distrib]

omit [StarModule ℂ A] in
theorem cycle_transfer (ht : ∀ a b, τ (a*b) = τ (b*a))
    (h : Transfers τ (fun _ : Fin 5 => 1)) : Transfer τ M := by
  intro X hX
  obtain ⟨d,hd,Y,hY,hl,hc⟩ := h X hX
  let σ := matrixUltratraceLinear d hd (hyperfilter ℕ)
  have hs : ∀ u v, σ (u*v) = σ (v*u) := matrixUltratrace_mul_comm d hd (hyperfilter ℕ)
  refine ⟨d,hd,Y,hY,hl,?_⟩
  rw [cycle_score hs,cycle_score ht]
  exact add_le_add (le_of_eq (congrArg (φ * ·) (Finset.sum_congr rfl fun i _ => hl i 2)))
    (mul_le_mul_of_nonneg_left hc (by norm_num))

end SynchronousBinary.Tsirelson.Split.Cycle
