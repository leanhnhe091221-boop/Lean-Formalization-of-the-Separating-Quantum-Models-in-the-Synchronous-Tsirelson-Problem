import SynchronousBinary.Tsirelson.FiveReflection
import SynchronousBinary.Tsirelson.Nonclosure

/-! The irrational scalar in §§6 and 7.5. The recursion converges geometrically
from 2 to the larger fixed point of x ↦ 5 - x/(x-1). Compactness of the moment
set preserves both scalar moment equations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
namespace SynchronousBinary.Tsirelson.Binary
open GrowthAnalysis QuantumCorrelations CommutingStrategy
open scoped TensorProduct ComplexOrder InnerProductSpace
variable {ι : Type}
open Filter Topology MatrixAnalysis
namespace FiveFrame

def golden : ℝ := (5+Real.sqrt 5)/2

lemma golden_ge : 3 ≤ golden := by
  unfold golden
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]

lemma fixed : next golden = golden := by
  have hd : golden-1 ≠ 0 := by linarith [golden_ge]
  rw [next]
  field_simp
  unfold golden
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

lemma bound {x : ℝ} (hx : 2 ≤ x) (hy : x ≤ golden) :
    2 ≤ next x ∧ next x ≤ golden ∧ golden-next x ≤ (golden-x)/2 := by
  have h₁ : 0 < x-1 := by linarith
  have h₂ : 2 ≤ golden-1 := by linarith [golden_ge]
  have h₃ : 0 < golden-1 := by linarith
  have ht : 2 ≤ (golden-1)*(x-1) := by nlinarith
  have he : golden-next x = (golden-x)/((golden-1)*(x-1)) := by
    calc
      _ = next golden-next x := by rw [fixed]
      _ = _ := by unfold next; field_simp; ring
  have hz : 0 ≤ golden-next x := he.symm ▸ div_nonneg (sub_nonneg.mpr hy) (by positivity)
  have hh : golden-next x ≤ (golden-x)/2 := by
    rw [he]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hy) (by norm_num) ht
  exact ⟨by linarith [golden_ge],by linarith,hh⟩

def level : ℕ → ℝ
  | 0 => 2
  | n+1 => next (level n)

lemma estimates (n : ℕ) :
    2 ≤ level n ∧ level n ≤ golden ∧ golden-level n ≤ (golden-2)*(1/2)^n := by
  induction n with
  | zero => simp only [level,pow_zero,mul_one]; exact ⟨le_rfl,by linarith [golden_ge],le_rfl⟩
  | succ n ih =>
    obtain ⟨h₀,h₁,h₂⟩ := bound ih.1 ih.2.1
    refine ⟨h₀,h₁,?_⟩
    rw [level,pow_succ]
    linarith only [ih.2.2,h₂]

theorem converges : Tendsto level atTop (𝓝 golden) := by
  have ht : Tendsto (fun n : ℕ => golden - (golden-2)*(1/2)^n) atTop (𝓝 golden) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul (golden-2)).const_sub golden
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => by linarith only [(estimates n).2.2]) (fun n => (estimates n).2.1)

theorem finite (n : ℕ) : ∃ d, Nonempty (FiveFrame (level n) d) := by
  induction n with
  | zero =>
    refine ⟨1,⟨⟨one_pos,![1,1,0,0,0],?_,?_⟩⟩⟩
    · intro i; fin_cases i <;> simp
    · rw [Fin.sum_univ_five]
      change (1 : CMatrix 1) + 1 + 0 + 0 + 0 = ((2:ℝ):ℂ) • 1
      norm_num [two_smul]
  | succ n ih =>
    obtain ⟨d,⟨r⟩⟩ := ih
    exact r.step (by linarith [(estimates n).1])

theorem limit_moments :
    ∃ m : Moments (Fin 5), MatrixApproximable m ∧
      ∑ i, m i i = golden ∧ ∑ i, ∑ j, m i j = golden^2 := by
  let f (m : Moments (Fin 5)) := (∑ i, m i i, ∑ i, ∑ j, m i j)
  have hc : Continuous f := by unfold f; fun_prop
  have hs := (matrixApproximable_isCompact.image hc).isClosed
  suffices h : (golden,golden^2) ∈ f '' {m | MatrixApproximable m} by
    obtain ⟨m,hm,he⟩ := h
    exact ⟨m,hm,Prod.mk.inj he⟩
  apply hs.mem_of_tendsto (converges.prodMk_nhds (converges.pow 2))
  apply Eventually.of_forall
  intro n
  obtain ⟨d,⟨r⟩⟩ := finite n
  let : NeZero d := ⟨r.size.ne'⟩
  obtain ⟨m,hm,h₁,h₂⟩ := scalar_sum_moments (P := r.P)
    (fun i => ⟨(r.proj i).isIdempotentElem.eq,(r.proj i).isSelfAdjoint.star_eq⟩) r.total
  exact ⟨m,matrixRealizable_approximable _ hm,Prod.ext h₁ h₂⟩

end FiveFrame
end SynchronousBinary.Tsirelson.Binary
