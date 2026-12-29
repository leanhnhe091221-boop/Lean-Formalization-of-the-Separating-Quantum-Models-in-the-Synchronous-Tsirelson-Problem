import SynchronousBinary.Tsirelson.SplitOrbit
import SynchronousBinary.RepresentedAmplifiedTrace
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-! Exact tracial upper bound in the splitting argument. The trial path
has the prescribed two-cluster laws for each parameter. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix Filter UnitaryConjugation MatrixSpectral
open scoped Topology ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {s x y : ι → ℝ}

section
variable {A : Type*} [Ring A] [Algebra ℂ A]

def mixture (τ : A →ₗ[ℂ] ℂ) (s t : ℝ) (p q : A) (n : ℕ) :=
  (τ (((s:ℂ) • (1:A) + (t:ℂ) • p)^n) + τ ((-((s:ℂ) • (1:A)) + (t:ℂ) • q)^n))/2

variable [StarRing A] [StarModule ℂ A]

theorem dif_sa {p q : A} (hp : IsSelfAdjoint p) (hq : IsSelfAdjoint q) :
    IsSelfAdjoint (dif p q) := by
  change star _ = _
  simp [dif,star_smul,hp.star_eq,hq.star_eq]

theorem rotated_sa {p q : A} (hp : IsSelfAdjoint p) (hq : IsSelfAdjoint q) (x y : ℝ) :
    IsSelfAdjoint (rotated x y p q) := by
  change (rotated x y p q)ᴴ = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotated,rotateDiag,mid,dif,star_smul,hp.star_eq,hq.star_eq]

theorem carrier_sa (s x y : ℝ) : IsSelfAdjoint (carrier (A:=A) s x y) := by
  change (carrier (A:=A) s x y)ᴴ = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [carrier,rotateDiag,star_smul]

end

section
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]

omit [PartialOrder B] [StarOrderedRing B] in
theorem trial_sa {K U V : B} (hk : star K = -K)
    (hu : IsSelfAdjoint U) (hv : IsSelfAdjoint V) (t : ℝ) :
    IsSelfAdjoint (trial K U V t) := by
  have h : IsSelfAdjoint (U + t • V) := by
    change star _ = _
    simp [star_smul,hu.star_eq,hv.star_eq]
  rw [trial,orbit,show NormedSpace.exp (t • (-K)) = star (NormedSpace.exp (t • K)) by
    rw [NormedSpace.star_exp,star_smul,star_trivial,hk]]
  exact h.conjugate _

theorem half_state (Φ : Half A ≃⋆ₐ[ℂ] B) (τ : A →ₚ[ℂ] ℂ) (hu : τ 1 = 1)
    (ht : ∀ a b, τ (a*b) = τ (b*a)) :
    ∃ ρ : B →ₚ[ℂ] ℂ, ρ 1 = 1 ∧ (∀ a b, ρ (a*b) = ρ (b*a)) ∧
      ∀ Z, ρ (Φ Z) = halfTrace τ.toLinearMap Z := by
  let ν := representedTrace Φ τ
  have hv := representedTrace_properties Φ τ hu ht
  let ρ : B →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ((2:ℂ)⁻¹ • ν.toLinearMap) (by
    intro z hz
    exact mul_nonneg (by positivity) (ν.map_nonneg hz))
  have he (a : B) : ρ a = (2:ℂ)⁻¹ * ν a := rfl
  refine ⟨ρ,?_,?_,?_⟩
  · rw [he]
    unfold ν
    rw [hv.1]
    norm_num
  · intro a b
    rw [he,he]
    exact congrArg ((2:ℂ)⁻¹ * ·) (hv.2 a b)
  · intro Z
    rw [he]
    unfold ν
    rw [representedTrace_map,Fin.sum_univ_two]
    change _ = (τ (Z 0 0)+τ (Z 1 1))/2
    ring

set_option maxHeartbeats 1600000 in
theorem Frame.upper_trial (h : Frame M s x y)
    (Φ : Half A ≃⋆ₐ[ℂ] B) (τ : A →ₚ[ℂ] ℂ) (hu : τ 1 = 1)
    (ht : ∀ a b, τ (a*b) = τ (b*a)) (X : ι ⊕ ι → A) (hx : ∀ i, IsSelfAdjoint (X i)) :
    ∃ (ρ : B →ₚ[ℂ] ℂ) (Z : ℝ → ι → B), ρ 1 = 1 ∧ (∀ a b, ρ (a*b) = ρ (b*a)) ∧
      (∀ t i, IsSelfAdjoint (Z t i)) ∧
      (∀ t i n, ρ (Z t i ^ n) =
        mixture τ.toLinearMap (s i) t (X (.inl i)) (X (.inr i)) n) ∧
      Tendsto (fun t => score ρ.toLinearMap M (Z t) / t^2) (𝓝[≠] 0)
        (𝓝 (score τ.toLinearMap (S M s x y) X / 4)) := by
  obtain ⟨ρ,hρ,htr,hmap⟩ := half_state Φ τ hu ht
  let b (i : ι) := mid (X (.inl i)) (X (.inr i))
  let c (i : ι) := dif (X (.inl i)) (X (.inr i))
  let f := -combine (solve M s x y) c
  let K (i : ι) := Φ (generator (s i) (f i))
  let U (i : ι) := Φ (carrier (s i) (x i) (y i))
  let V (i : ι) := Φ (rotated (x i) (y i) (X (.inl i)) (X (.inr i)))
  have hk (i) : star (K i) = -K i := by
    have hf : IsSelfAdjoint (f i) :=
      (combine_sa (solve M s x y) (fun j => dif_sa (hx (.inl j)) (hx (.inr j))) i).neg
    unfold K
    rw [← map_star,generator_skew _ hf,map_neg]
  refine ⟨ρ,fun t i => trial (K i) (U i) (V i) t,hρ,htr,?_,?_,?_⟩
  · exact fun t i => trial_sa (hk i) ((carrier_sa _ _ _).map Φ)
      ((rotated_sa (hx _) (hx _) _ _).map Φ) t
  · intro t i n
    change ρ.toLinearMap _ = _
    rw [trial_laws (τ:=ρ.toLinearMap) htr _ _ _ (hk i),← Complex.coe_smul]
    unfold U V
    rw [← map_smul, ← map_add,affine_rotated, ← map_pow]
    exact (hmap _).trans (mixture_moments _ (h.unit i) _ _ n)
  have hkernel : combine M U = 0 := by
    funext i
    have hh := congrArg Φ (congrFun (h.carrier_kernel (A:=A)) i)
    simpa only [U,combine, map_sum,map_smul,Pi.zero_apply,map_zero] using hh
  have hlim := score_limit (τ:=ρ.toLinearMap) h.positive htr (map_continuous ρ) K U V hkernel
  have hvel (i) : V i + (K i*U i - U i*K i) = Φ (velocity x y b c f 0 i) := by
    unfold V K U rotated
    rw [← map_mul,← map_mul,← map_sub,← map_add,generator_velocity (h.scales i)]
    rfl
  simp_rw [hvel] at hlim
  have hscore : score ρ.toLinearMap M (fun i => Φ (velocity x y b c f 0 i)) =
      score (halfTrace τ.toLinearMap) M (velocity x y b c f 0) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← map_mul]
    exact congrArg (fun z : ℂ => M i j * z.re) (hmap _)
  have hX : Sum.elim (b+c) (b-c) = X := by
    funext i
    rcases i with i|i
    · exact mid_add_dif _ _
    · exact mid_sub_dif _ _
  rw [hscore,h.optimal_velocity (τ:=τ.toLinearMap) ht,hX] at hlim
  exact hlim

end
end SynchronousBinary.Tsirelson.Split
