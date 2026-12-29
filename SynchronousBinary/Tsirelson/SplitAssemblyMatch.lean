import SynchronousBinary.Tsirelson.SplitAssemblyEstimate

/-! Changing to the common Pauli frame. A unitary matching the two
symmetries transports the two conditional laws and commutation relation.
We track its rescaled distance from the identity in the normalized trace. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix
set_option maxHeartbeats 1000000

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {τ : A →ₗ[ℂ] ℂ} {φ : A →⋆ₐ[ℂ] Half A}

theorem pauli_direction {U V : A}
    (hu : IsSelfAdjoint U) (hv : IsSelfAdjoint V)
    (hu2 : U*U=1) (hv2 : V*V=1) (hanti : U*V = -(V*U))
    {x y : ℝ} (hn : x^2+y^2=1) (hp : ∀ a, halfTrace τ (φ a) = τ a)
    (hf : φ ((x:ℂ) • U + (y:ℂ) • V) = carrier 1 x y) :
    let N := (x:ℂ) • U + (y:ℂ) • V
    IsSelfAdjoint N ∧ N*N=1 ∧ τ N = 0 := by
  refine ⟨?_,?_,?_⟩
  · change star _ = _
    simp [star_smul,hu.star_eq,hv.star_eq]
  · have hc : (x:ℂ)^2 + (y:ℂ)^2 = 1 := by exact_mod_cast hn
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hu2,hv2,hanti]
    calc
      _ = ((x:ℂ)^2 + (y:ℂ)^2) • (1:A) := by module
      _ = 1 := by rw [hc,one_smul]
  · rw [← hp,hf]
    simp [carrier,rotateDiag,halfTrace]

omit [StarModule ℂ A] in
theorem score_map {ι : Type*} [Fintype ι]
    (hp : ∀ a, halfTrace τ (φ a) = τ a) (M : Matrix ι ι ℝ) (Z : ι → A) :
    score (halfTrace τ) M (φ ∘ Z) = score τ M Z := by
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (fun z : ℂ => M i j * z.re)
      ((congrArg (halfTrace τ) (map_mul φ (Z i) (Z j)).symm).trans (hp _))

theorem gram_smul_real (τ : A →ₗ[ℂ] ℂ) (t : ℝ) (a : A) :
    gram τ ((t:ℂ) • a) = t^2 * gram τ a := by
  simp only [gram,star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,
    mul_smul_comm,map_smul,smul_eq_mul,Complex.re_ofReal_mul]
  ring

omit [StarModule ℂ A] in
theorem gram_map (hp : ∀ a, halfTrace τ (φ a) = τ a) (a : A) :
    gram (halfTrace τ) (φ a) = gram τ a := by
  rw [gram,← map_star,← map_mul,hp,gram]

theorem scaled_unitary (hp : ∀ a, halfTrace τ (φ a) = τ a)
    {u : A} (hu : u * star u = 1) {t K : ℝ} (ht : 0 < t)
    (hg : gram τ (u-1) ≤ K*t^2) :
    ∃ r : Half A, gram (halfTrace τ) r ≤ K ∧
      1 + (t:ℂ) • r = φ u ∧ (1 + (t:ℂ) • r) * star (1 + (t:ℂ) • r) = 1 := by
  let r := (t:ℂ)⁻¹ • φ (u-1)
  have hh : (t:ℂ) • r = φ (u-1) := by
    rw [show r = (t:ℂ)⁻¹ • φ (u-1) by rfl,smul_smul,mul_inv_cancel₀
      (show (t:ℂ) ≠ 0 by exact_mod_cast ht.ne'),one_smul]
  have he : 1 + (t:ℂ) • r = φ u := by rw [hh,map_sub,map_one,add_sub_cancel]
  refine ⟨r,?_,he,?_⟩
  · apply le_of_mul_le_mul_left _ (by positivity : 0<t^2)
    rw [← gram_smul_real,hh,gram_map hp,mul_comm]
    exact hg
  rw [he,← map_star,← map_mul,hu,map_one]

omit [StarRing A] [StarModule ℂ A] in
theorem smul_carrier (s x y : ℝ) :
    (s:ℂ) • carrier (A:=A) 1 x y = carrier s x y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [carrier,rotateDiag,smul_smul,mul_comm]

omit [StarModule ℂ A] in
theorem transport_to_carrier (htr : ∀ a b, τ (a*b) = τ (b*a))
    (hp : ∀ a, halfTrace τ (φ a) = τ a)
    {u N T D Z : A} {x y s t : ℝ} (hf : φ N = carrier 1 x y)
    (h₁ : star u*u=1) (h₂ : u*star u=1) (h₃ : u*N*star u=T)
    (hd : IsSelfAdjoint D) (hc : D*T=T*D) (hz : Z = (s:ℂ) • T + (t:ℂ) • D) :
    ∃ D' : Half A, IsSelfAdjoint D' ∧ D' * carrier 1 x y = carrier 1 x y * D' ∧
      φ Z = φ u * (carrier s x y + (t:ℂ) • D') * star (φ u) ∧
      ∀ k : ℕ,
        halfTrace τ ((1 + carrier 1 x y) * D'^k) = τ ((1+T)*D^k) ∧
        halfTrace τ ((1 - carrier 1 x y) * D'^k) = τ ((1-T)*D^k) := by
  let v : unitary A := ⟨star u,by
    change star (star u) * star u = 1 ∧ star u * star (star u) = 1
    rw [star_star]
    exact ⟨h₂,h₁⟩⟩
  let F := Unitary.conjStarAlgAut ℂ A v
  have hF (a) : F a = star u*a*u := by
    rw [show F = Unitary.conjStarAlgAut ℂ A v from rfl,Unitary.conjStarAlgAut_apply]
    change star u * a * star (star u) = _
    rw [star_star]
  have hFT : φ (F T) = carrier 1 x y := by
    rw [hF,← h₃,← mul_assoc,← mul_assoc,h₁,one_mul,mul_assoc,h₁,mul_one,hf]
  have hτ (a) : halfTrace τ (φ (F a)) = τ a := by
    rw [hp,hF,htr _ u,← mul_assoc,h₂,one_mul]
  have hz' : u * F Z * star u = Z := by
    rw [hF,← mul_assoc,← mul_assoc,h₂,one_mul,mul_assoc,h₂,mul_one]
  refine ⟨φ (F D),(hd.map F).map φ,?_,?_,?_⟩
  · rw [← hFT,← map_mul,← map_mul,← map_mul,← map_mul,hc]
  · have hZ : φ (F Z) = carrier s x y + (t:ℂ) • φ (F D) := by
      simp only [hz,map_add,map_smul,hFT,smul_carrier]
    rw [← hZ,← map_star,← map_mul,← map_mul,hz']
  · intro k
    constructor
    · simpa only [map_mul,map_add,map_pow,map_one,hFT] using hτ ((1+T)*D^k)
    · simpa only [map_mul,map_sub,map_pow,map_one,hFT] using hτ ((1-T)*D^k)

end SynchronousBinary.Tsirelson.Split
