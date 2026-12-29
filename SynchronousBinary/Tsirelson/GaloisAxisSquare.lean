import SynchronousBinary.Tsirelson.GaloisAxisBlock
import SynchronousBinary.Tsirelson.PermuteBranch

/-! Appendix A.1. A one-parameter test suffices to certify all sign
changes over an integrally closed parameter ring. The specialization
itself need not be injective. In particular the diagonal coefficient
can be fixed to any nonzero real value before testing the discriminants. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Permute
open Polynomial
variable {F R : Type*} [Field F] [CommRing R] [IsIntegrallyClosed R] {ι J : Type*}

theorem nonsquare_of_specialization (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {S : Type*} [CommRing S] (φ : R →+* S) {p : R} (hp : ¬ IsSquare (φ p)) :
    ¬ IsSquare (algebraMap R K p) := by
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := R) (x := x) (show 0 < 2 by decide)
    (by rw [sq,← hx]; exact isIntegral_algebraMap)
  have hy : p = y * y := IsFractionRing.injective R K (hx.trans (map_mul _ _ _).symm)
  exact hp ⟨φ y,by rw [hy,map_mul]⟩

theorem Isolated.specialized (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (φ : R →+* F[X]) (p : J → R) (h : Isolated (fun i => φ (p i)))
    (s : Finset J) (hs : s.Nonempty) :
    ¬ IsSquare (∏ i ∈ s, algebraMap R K (p i)) := by
  rw [← map_prod]
  apply nonsquare_of_specialization K φ
  rw [map_prod]
  exact h.nonsquare s hs

/-- For each edge with coordinates `x,-x`, the normalized real slope is
`(h/x)/(u*x)`. Distinct centers `x²` give distinct slopes. -/
theorem isolated_reflection_disc (u h : ℝ) (x q : J → ℝ)
    (hu : u ≠ 0) (hh : h ≠ 0) (hx : ∀ i, x i ≠ 0)
    (hq : ∀ i, 0 < q i) (hi : Function.Injective (fun i => x i ^ 2)) :
    Isolated (fun i => disc ((u * x i : ℝ) : ℂ) ((h / x i : ℝ) : ℂ) (q i : ℂ)) := by
  refine isolated_real_disc (fun i => u * x i) (fun i => h / x i) q
    (fun i => mul_ne_zero hu (hx i)) hq ?_
  intro i j he
  change h / x i / (u * x i) = h / x j / (u * x j) at he
  apply hi
  dsimp
  field_simp [hx,hu,hh] at he
  exact he.symm

variable {K L : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [CharZero K] [IsGalois K L] [FiniteDimensional K L]
  [DecidableEq ι] [Fintype J]

/-- A single reflection edge can be swapped while fixing all other
roots as soon as the specialized discriminants have the physical form. -/
theorem block_flip_of_reflection_disc (a b : J → ι) (p : J → R) (c : J → K) (e : ι → L)
    (he : Function.Injective e) (hab : ∀ i, a i ≠ b i)
    (hsq : ∀ i k, k = a i ∨ k = b i →
      (e k - algebraMap K L (c i))^2 = algebraMap K L (algebraMap R K (p i)))
    (hfix : ∀ k, (∀ i, k ≠ a i ∧ k ≠ b i) → ∃ t : K, e k = algebraMap K L t)
    (φ : R →+* ℂ[X]) (u h : ℝ) (x q : J → ℝ)
    (hu : u ≠ 0) (hh : h ≠ 0) (hx : ∀ i, x i ≠ 0)
    (hq : ∀ i, 0 < q i) (hi : Function.Injective (fun i => x i ^ 2))
    (hφ : ∀ i, φ (p i) = disc ((u * x i : ℝ) : ℂ) ((h / x i : ℝ) : ℂ) (q i : ℂ))
    (i : J) : ∃ σ : L ≃ₐ[K] L, ∀ k, σ (e k) = e (Equiv.swap (a i) (b i) k) := by
  apply block_flip a b (fun j => algebraMap R K (p j)) c e he hab hsq hfix _ i
  apply Isolated.specialized K φ p
  simp_rw [hφ]
  exact isolated_reflection_disc u h x q hu hh hx hq hi

end SynchronousBinary.Tsirelson.Permute
