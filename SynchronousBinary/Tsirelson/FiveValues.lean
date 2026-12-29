import SynchronousBinary.Tsirelson.FiveReady
import SynchronousBinary.Tsirelson.RestrictedScalar
import SynchronousBinary.Tsirelson.BandOperators
import SynchronousBinary.TraceFiniteness

/-! Both variational sets in Theorem 5.1 are nonempty and bounded below.
Every full-matrix ultraproduct, over any free ultrafilter, is an admissible
source. The forward comparison will need only the fixed hyperfilter. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
namespace SynchronousBinary.Tsirelson.Five
open Restricted Filter MatrixAnalysis VonNeumannFactor
open scoped ComplexOrder CStarAlgebra Topology
open TracialUltrapower
variable {n : ℕ} {S : Source}

theorem Allowed.contains (hS : Allowed S) {Y : Space.{0}} (hy : matrixProducts Y) : S Y := by
  rcases hS with rfl | ⟨F,_,_,rfl⟩
  · trivial
  obtain ⟨d,hd,U,hU,φ,hφ⟩ := hy
  obtain ⟨f,_,ht⟩ := scalar_embedding F d hd U hU
  refine ⟨d,hd,U,hU,f.comp φ.symm.toStarAlgHom,fun y => ?_⟩
  change (Restricted.product (fun i => F.amp (d i) (hd i)) U).tr (f (φ.symm y)) = Y.tr y
  rw [ht,← hφ,φ.apply_symm_apply]

variable (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (a : ℝ) (y : Fin n → ℝ)

theorem matrix_subset (hS : Allowed S) : values matrixProducts C b a y ⊆ values S C b a y := by
  rintro _ ⟨X,hx,h⟩
  exact ⟨X,hS.contains hx,h⟩

theorem matrix_nonempty : (values matrixProducts C b a y).Nonempty := by
  let d : ℕ → ℕ := fun _ => 1
  have hd : ∀ i, 0 < d i := fun _ => one_pos
  obtain ⟨M,τ,φ,h₁,ht,hf,hn,hφ⟩ :=
    exists_normal_matrix_ultraproduct d hd (hyperfilter ℕ) Nat.hyperfilter_le_atTop
  let X : Space.{0} := ⟨_,M,τ,h₁,ht⟩
  exact ⟨_,X,⟨d,hd,_,Nat.hyperfilter_le_atTop,φ,hφ⟩,⟨hf,hn⟩,
    fun _ => 0, fun _ => IsStarProjection.zero _,rfl⟩

lemma trace_le (X : Space.{0}) (x : X.Alg) : |(X.tr x).re| ≤ ‖x‖ :=
  (Complex.abs_re_le_norm _).trans ((norm_trace_le_traceTwoNorm X.tr X.one _).trans
    (traceTwoNorm_le X.tr X.one _))

def budget : ℝ :=
  (∑ j, ∑ i ∈ Finset.Iio j, |C i j|) + (∑ i, |b i|) +
    |a| * ∑ k, (4 + |y k|)

theorem objective_bound (X : Space.{0}) (P : Fin 4 → X.Alg)
    (hp : ∀ i, IsStarProjection (P i)) :
    |objective C b a y X P| ≤ budget C b a y := by
  have h (i : Fin 4) : ‖P i‖ ≤ 1 := (hp i).norm_le
  have hP : ‖∑ i, P i‖ ≤ 4 :=
    (norm_sum_le _ _).trans (by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))
  have hQ (i j) : ‖P i * P j‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul (h i) (h j) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  have h₁ (i j) : |C i j * (X.tr (P i * P j)).re| ≤ |C i j| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((trace_le X _).trans (hQ i j))
  have h₂ (i) : |b i * (X.tr (P i)).re| ≤ |b i| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((trace_le X _).trans (h i))
  have h₃ (k) : |(X.tr ((∑ i, P i) - y k • (1 : X.Alg))⁺).re| ≤ 4 + |y k| := by
    refine (trace_le X _).trans ((CStarAlgebra.norm_posPart_le _).trans
      ((norm_sub_le _ _).trans (add_le_add hP ?_)))
    rw [norm_smul,Real.norm_eq_abs,norm_one,mul_one]
  unfold objective budget
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h₁ i j)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h₂ i)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => h₃ k)) (abs_nonneg _)

theorem lower_bound (S : Source) : BddBelow (values S C b a y) := by
  refine ⟨-budget C b a y,?_⟩
  rintro _ ⟨X,_,_,P,hp,rfl⟩
  exact (abs_le.mp (objective_bound C b a y X P hp)).1

theorem infima_of_comparison (hS : Allowed S)
    (h : ∀ z ∈ values S C b a y, ∃ w ∈ values matrixProducts C b a y, w ≤ z) :
    sInf (values S C b a y) = sInf (values matrixProducts C b a y) := by
  have hne := matrix_nonempty C b a y
  have hi := matrix_subset C b a y hS
  refine le_antisymm (csInf_le_csInf (lower_bound C b a y S) hne hi)
    (le_csInf (hne.mono hi) ?_)
  intro z hz
  obtain ⟨w,hw,hle⟩ := h z hz
  exact (csInf_le (lower_bound C b a y matrixProducts) hw).trans hle

end SynchronousBinary.Tsirelson.Five
