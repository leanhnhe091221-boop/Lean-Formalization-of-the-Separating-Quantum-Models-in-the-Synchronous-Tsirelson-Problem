import SynchronousBinary.Tsirelson.PermutePencil
import SynchronousBinary.Tsirelson.PermuteField

/-! Appendix A.1. At algebraically independent physical parameters
the entire symmetric group acts on the labeled roots. This transfers
independence of one set of gaps to every choice of distinct labels. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixA
open Matrix Permute Polynomial Filter Topology
set_option maxHeartbeats 2200000

variable {n : ℕ} {q : Rigid.Weights n} {x : Fin 8 → ℝ}

def Matches.H_reflection (h : Matches q (pad8 x)) (hx : AlgebraicIndependent ℚ x) :
    Reflection (baseD q x) (fieldH Fin.val (dim n) (pad8 x)) (src q.first) (tgt q.first) := by
  have hv : q.first.u ≠ q.first.v := by
    change q.u ≠ q.v
    rw [h.u,h.v]
    change 1 ≠ x 0
    intro he
    exact hx.transcendental 0 (he ▸ isAlgebraic_one)
  have hu : x 4 ≠ 0 := fun he => fifth_not_mem hx (he.symm ▸ (firstFour x).zero_mem)
  exact matched_reflection q q.first _ _ q.x_injective hv h.changeH (x 4) hu (x 3) 0
    (fun _ => (add_zero _).symm)

def Matches.G_reflection (h : Matches q (pad8 x)) (hx : AlgebraicIndependent ℚ x) :
    Reflection (baseD q x) (fieldG Fin.val (dim n) (pad8 x)) (src q.second) (tgt q.second) := by
  have hi : Function.Injective q.second.x :=
    fun _ _ he => q.x_injective (sub_right_inj.mp he)
  apply matched_reflection q q.second _ _ hi h.different h.changeG _ (h.second_slope hx)
    (x 3) (x 3*q.b^2 + x 4*q.b)
  intro i
  change x 3*q.x i^2 + x 4*q.x i =
    x 3*(q.b-q.x i)^2 + (-(2*x 3*q.b) - x 4)*(q.b-q.x i) + _
  ring

theorem fieldK_realFull (q : Rigid.Weights n) (x : Fin 8 → ℝ)
    (h : Matches q (pad8 x)) (hx : AlgebraicIndependent ℚ x)
    (r : Rigid.Site n → ℝ)
    (hp : (fieldK (Fin.val : Rigid.Site n → ℕ) (dim n) (pad8 x)).charpoly =
      ∏ i, (X - C (r i))) : RealFull r := by
  apply real_full_pencil (h.H_reflection hx) (h.G_reflection hx) (edges_cover q)
    (h.D_injective hx) (firstFive x) h.D_mem h.H_mem h.G_mem ![x 5,x 6,x 7]
    (independent_last_three x hx) r
  have hbase : (pad8 x) 3 • q.first.D ^ 2 + (pad8 x) 4 • q.first.D = diagonal (baseD q x) := by
    ext i j
    simp only [Rigid.Pair.D,diagonal_pow,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,diagonal_apply,Pi.pow_apply]
    by_cases hij : i = j
    · rw [if_pos hij,if_pos hij,if_pos hij]
      rfl
    simp [hij]
  rw [h.K_eq,hbase] at hp
  exact hp

theorem Matches.eigen_full (h : Matches q (pad8 x)) (hx : AlgebraicIndependent ℚ x) :
    RealFull (eigen q x) :=
  fieldK_realFull q x h hx _ h.charpoly_eigen

theorem eventual_every_gap :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin 8 → ℝ, AlgebraicIndependent ℚ x →
      ∀ q : Rigid.Weights n, Matches q (pad8 x) →
      ∀ f : Option (Fin 8) → Rigid.Site n,
        Function.Injective f → AlgebraicIndependent ℚ (gaps q x f) := by
  filter_upwards [eventual_physical_all] with n hn
  exact fun x hx q h => hn x hx q h (h.eigen_full hx)

theorem eventual_generic_every_gap :
    ∀ᶠ n : ℕ in atTop, ∀ x₀ : Fin 8 → ℝ, weightsOf x₀ = 1 →
      ∃ᶠ x in 𝓝 x₀, AlgebraicIndependent ℚ x ∧ ∃ q : Rigid.Weights n,
        Matches q (pad8 x) ∧ Rigid.Admissible q ∧ RealFull (eigen q x) ∧
          ∀ f : Option (Fin 8) → Rigid.Site n,
            Function.Injective f → AlgebraicIndependent ℚ (gaps q x f) := by
  filter_upwards [eventual_every_gap] with n hn
  intro x₀ h₀
  apply (frequent_parameters n x₀ h₀).mono
  rintro x ⟨hx,q,hq,had⟩
  exact ⟨hx,q,hq,had,hq.eigen_full hx,hn x hx q hq⟩

end SynchronousBinary.Tsirelson.AppendixA
