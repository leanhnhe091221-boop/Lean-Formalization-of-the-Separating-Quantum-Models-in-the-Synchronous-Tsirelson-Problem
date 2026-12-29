import Mathlib.Topology.PartitionOfUnity
import Mathlib.Tactic

/-! Simultaneous approximation from below for the intercept and slope
of a continuous family of supporting affine functions. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.SmoothTrace

abbrev Interval := Set.Icc (0:ℝ) 4
abbrev Fn := C(Interval,ℝ)
def coord : Fn := ⟨Subtype.val,continuous_subtype_val⟩

theorem finite_approx (a b : Fn) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Finset Interval) (ρ : ↥s → Fn), (∀ i, 0 ≤ ρ i) ∧ (∑ i, ρ i) = 1 ∧
      a - ε • (1:Fn) ≤ ∑ i, a i.val • ρ i ∧ b - ε • (1:Fn) ≤ ∑ i, b i.val • ρ i := by
  let U (x : Interval) := {y | a y - ε < a x ∧ b y - ε < b x}
  have hU (x : Interval) : IsOpen (U x) :=
    (isOpen_lt (a.continuous.sub continuous_const) continuous_const).inter
      (isOpen_lt (b.continuous.sub continuous_const) continuous_const)
  have hcov : Set.univ ⊆ ⋃ x, U x := fun y _ =>
    Set.mem_iUnion.mpr ⟨y,sub_lt_self _ he,sub_lt_self _ he⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  have hc : Set.univ ⊆ ⋃ i : ↥s, U i.val := by
    intro y hy
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hy)
    obtain ⟨h,hi⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : ↥s => U i.val) (fun _ => hU _) hc
  have hone (y : Interval) : ∑ i, ρ i y = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ y)
  have hle (g : Fn) (hg : ∀ x y, y ∈ U x → g y - ε < g x) :
      g - ε • (1:Fn) ≤ ∑ i : ↥s, g i.val • ρ i := by
    intro y
    change (g - ε • (1:Fn)) y ≤ (∑ i : ↥s, g i.val • ρ i) y
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
      smul_eq_mul,mul_one,ContinuousMap.sum_apply]
    calc
      g y - ε = ∑ i, (g y - ε) * ρ i y := by rw [←Finset.mul_sum,hone,mul_one]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : ρ i y = 0
        · simp [hi]
        exact mul_le_mul_of_nonneg_right
          (hg _ _ (hρ i (subset_tsupport (ρ i) hi))).le (ρ.nonneg i y)
  exact ⟨s,ρ,ρ.nonneg,by ext y; rw [ContinuousMap.sum_apply,hone];rfl,
    hle _ (fun _ _ h => h.1),hle _ (fun _ _ h => h.2)⟩

end SynchronousBinary.Tsirelson.SmoothTrace
