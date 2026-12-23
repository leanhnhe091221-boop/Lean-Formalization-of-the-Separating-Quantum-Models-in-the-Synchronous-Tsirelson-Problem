import SynchronousBinary.Four.Approximation.FourObjectiveDefinitions
import SynchronousBinary.Four.Approximation.FourGenericWeights
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! A separating functional can be perturbed to generic weights before
maximization. Compactness of the actual tracial moment set is still required
to apply the abstract result below to the paper's moment set. -/
noncomputable section
namespace SynchronousBinary.FourGraded
open Set

theorem fourObjective_continuous (b : Fin 4 → ℝ) (a : Fin 6 → ℝ) :
    Continuous (fourObjective b a) := by
  unfold fourObjective edgeMoments
  fun_prop

theorem fourObjective_perturbation (b : Fin 4 → ℝ) (a c : Fin 6 → ℝ)
    (m : Moments (Fin 4)) (hm : ∀ e, |edgeMoments m e| ≤ 1) :
    |fourObjective b a m-fourObjective b c m| ≤ ∑ e, |a e-c e| := by
  have he : fourObjective b a m-fourObjective b c m =
      ∑ e, (a e-c e)*edgeMoments m e := by
    simp only [fourObjective,sub_mul,Finset.sum_sub_distrib]
    ring
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro e _
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_left (hm e) (abs_nonneg (a e-c e))

theorem exists_generic_strict_separator (b : Fin 4 → ℝ) (c : Fin 6 → ℝ)
    (D : Set (Moments (Fin 4))) (m₀ : Moments (Fin 4))
    (h₀ : ∀ e, |edgeMoments m₀ e| ≤ 1)
    (hD : ∀ m ∈ D, ∀ e, |edgeMoments m e| ≤ 1)
    (δ : ℝ) (hδ : 0<δ)
    (hsep : ∀ m ∈ D, fourObjective b c m+δ ≤ fourObjective b c m₀) :
    ∃ a : Fin 6 → ℝ, AlgebraicIndependent ℚ a ∧
      ∀ m ∈ D, fourObjective b a m < fourObjective b a m₀ := by
  let U : Set (Fin 6 → ℝ) := {a | ∑ e, |a e-c e| < δ/3}
  have hopen : IsOpen U := by
    apply isOpen_lt _ continuous_const
    fun_prop
  have hne : U.Nonempty := ⟨c,by dsimp [U]; simp; linarith⟩
  obtain ⟨a,haU,ha⟩ := exists_generic_weights_in_open hopen hne
  refine ⟨a,ha,?_⟩
  intro m hm
  have h1 := (abs_le.mp (fourObjective_perturbation b a c m (hD m hm))).2
  have h2 := (abs_le.mp (fourObjective_perturbation b a c m₀ h₀)).1
  have h3 := hsep m hm
  change ∑ e, |a e-c e| < δ/3 at haU
  linarith

theorem exists_generic_separated_maximum (S D : Set (Moments (Fin 4)))
    (hS : IsCompact S) (m₀ : Moments (Fin 4)) (hm₀ : m₀ ∈ S)
    (h₀ : ∀ e, |edgeMoments m₀ e| ≤ 1)
    (hD : ∀ m ∈ D, ∀ e, |edgeMoments m e| ≤ 1)
    (b : Fin 4 → ℝ) (c : Fin 6 → ℝ) (δ : ℝ) (hδ : 0<δ)
    (hsep : ∀ m ∈ D, fourObjective b c m+δ ≤ fourObjective b c m₀) :
    ∃ (a : Fin 6 → ℝ) (m : Moments (Fin 4)),
      AlgebraicIndependent ℚ a ∧ m ∈ S ∧ m ∉ D ∧
      IsMaxOn (fourObjective b a) S m ∧
      ∀ d ∈ D, fourObjective b a d < fourObjective b a m := by
  obtain ⟨a,ha,hsep'⟩ := exists_generic_strict_separator b c D m₀ h₀ hD δ hδ hsep
  obtain ⟨m,hm,hmax⟩ := hS.exists_isMaxOn ⟨m₀,hm₀⟩ (fourObjective_continuous b a).continuousOn
  have hstrict : ∀ d ∈ D, fourObjective b a d < fourObjective b a m :=
    fun d hd => (hsep' d hd).trans_le (hmax hm₀)
  exact ⟨a,m,ha,hm,fun hd => (lt_self_iff_false _).mp (hstrict m hd),hmax,hstrict⟩

end SynchronousBinary.FourGraded
