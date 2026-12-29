import SynchronousBinary.Tsirelson.SplitVelocity

/-! Pauli coordinates over a general complex star algebra. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix

variable {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℂ A]
    {τ : A →ₗ[ℂ] ℂ} {M : Matrix ι ι ℝ} {s x y : ι → ℝ}

abbrev Half (A : Type*) := Matrix (Fin 2) (Fin 2) A

def halfTrace (τ : A →ₗ[ℂ] ℂ) : Half A →ₗ[ℂ] ℂ where
  toFun X := (τ (X 0 0) + τ (X 1 1))/2
  map_add' X Y := by simp; ring
  map_smul' c X := by simp; ring

def pauli (b z r g : A) : Half A :=
  !![b+z, r-Complex.I • g; r+Complex.I • g, b-z]

def velocity (x y : ι → ℝ) (b c f g : ι → A) (i : ι) : Half A :=
  pauli (b i) ((x i:ℂ) • c i - (y i:ℂ) • f i) ((y i:ℂ) • c i + (x i:ℂ) • f i) (g i)

theorem pauli_pair (τ : A →ₗ[ℂ] ℂ) (b z r g b' z' r' g' : A) :
    halfTrace τ (pauli b z r g * pauli b' z' r' g') =
      τ (b*b') + τ (z*z') + τ (r*r') + τ (g*g') := by
  change (τ ((pauli b z r g * pauli b' z' r' g') 0 0) +
    τ ((pauli b z r g * pauli b' z' r' g') 1 1))/2 = _
  simp [pauli,mul_apply,Fin.sum_univ_two,add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,
    mul_smul_comm, ← mul_assoc,Complex.I_mul_I]
  ring

theorem velocity_pair (τ : A →ₗ[ℂ] ℂ) (x y : ι → ℝ) (b c f g : ι → A) (i j : ι) :
    (halfTrace τ (velocity x y b c f g i * velocity x y b c f g j)).re =
      (τ (b i*b j)).re + (τ (g i*g j)).re +
      (x i*x j + y i*y j) * ((τ (c i*c j)).re + (τ (f i*f j)).re) +
      (x i*y j - y i*x j) * ((τ (f i*c j)).re - (τ (c i*f j)).re) := by
  simp only [velocity, pauli_pair,add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,
    mul_smul_comm,map_add,map_sub,map_smul,smul_eq_mul,Complex.add_re,Complex.sub_re,
    Complex.re_ofReal_mul]
  ring

theorem velocity_score (hm : M.PosSemidef) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (x y : ι → ℝ) (b c f g : ι → A) :
    score (halfTrace τ) M (velocity x y b c f g) =
    score τ M b + score τ M g +
      (score τ (D M x y) c + score τ (D M x y) f + 2 * bil τ (R M x y) f c) := by
  have he : score (halfTrace τ) M (velocity x y b c f g) =
      score τ M b + score τ M g +
        (score τ (D M x y) c + score τ (D M x y) f +
         (bil τ (R M x y) f c - bil τ (R M x y) c f)) := by
    simp only [score,bil,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [velocity_pair]
    simp only [D,R,of_apply]
    ring
  rw [he,cross_skew ht hm x y c f]
  ring

variable [DecidableEq ι]

theorem Frame.optimal_velocity (h : Frame M s x y) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (b c : ι → A) :
    score (halfTrace τ) M (velocity x y b c (-combine (solve M s x y) c) 0) =
      score τ (S M s x y) (Sum.elim (b+c) (b-c))/4 := by
  rw [velocity_score h.positive ht,h.minimum_operator ht,neg_add_cancel]
  simp [score,bil]

theorem Frame.lower_velocity [StarRing A] [StarModule ℂ A]
    (h : Frame M s x y) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (hpos : ∀ a, 0 ≤ (τ (star a * a)).re)
    (b c f g : ι → A) (hc : ∀ i, IsSelfAdjoint (c i)) (hf : ∀ i, IsSelfAdjoint (f i))
    (hg : ∀ i, IsSelfAdjoint (g i)) :
    score τ (S M s x y) (Sum.elim (b+c) (b-c))/4 ≤
      score (halfTrace τ) M (velocity x y b c f g) := by
  rw [velocity_score h.positive ht,h.minimum_operator ht]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (score_pos (D_psd h.positive x y) hpos fun i => (hf i).add (combine_sa _ hc i)))
    (score_pos h.positive hpos hg)

end SynchronousBinary.Tsirelson.Split
