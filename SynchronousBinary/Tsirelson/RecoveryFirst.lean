import SynchronousBinary.Tsirelson.RecoveryTrial
import SynchronousBinary.Tsirelson.RecoveryEncoding

/-! Fixed spacing, varying matrix tuples: cancellation and compactness
give both parts of (6.4). -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Recovery
open Filter Topology
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ}

theorem location_injective {d : ℝ} (hd : 0 < d) (hl : d ≤ 1) :
    Function.Injective (location (m := m) d) := by
  intro u v he
  by_contra hne
  exact gap_ne hd hl u v hne (by rw [gap_eq,he,sub_self])

theorem Trial.power_tests (S : Trial (Index m)) (T : ℕ → Trial (Index m))
    (hw : ∀ n, (T n).weight = S.weight)
    {a : Index m → ℝ} (hi : Function.Injective a)
    (t : ℕ → ℝ) (ht : ∀ n, t n ≠ 0) (hle : ∀ n, |t n| ≤ 1) (ht0 : Tendsto t atTop (𝓝 0))
    (h : ∀ n k, (T n).increment a (t n) k = S.increment a (t n) k) :
    PowerTests a (fun n => S.variation (T n) (t n))
      (fun n => (T n).moments - S.moments) := by
  intro k
  have hh := ht0.abs.const_mul (4 * powerBound (∑ u, |a u|) k / S.weight)
  rw [abs_zero,mul_zero] at hh
  have hh' := hh.neg
  rw [neg_zero] at hh'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hh' hh
  · exact fun n => (abs_le.mp (S.compare (T n) (hw n) a hi (t n) (ht n) (hle n) k (h n k))).1
  · exact fun n => (abs_le.mp (S.compare (T n) (hw n) a hi (t n) (ht n) (hle n) k (h n k))).2

def Matches (S T : Trial (Index m)) (δ t : ℝ) : Prop :=
  MatrixPOVMApproximable T.moments ∧ T.weight = S.weight ∧
  (∀ k, T.increment (location 1) t k = S.increment (location 1) t k) ∧
  (∀ k, T.increment (location δ) (-t) k = S.increment (location δ) (-t) k)

/-- Passing to a subsequence at fixed spacing preserves both comparisons,
even when no first-order error vector converges. -/
theorem first_limit_of_matches (M : Moments (Fin m)) (S : Trial (Index m))
    (he : S.moments = copies M)
    (H : ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      ∀ t : ℝ, 0 < t → ∃ T, Matches S T δ t) : FirstLimit M := by
  intro δ hp hl
  let t (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ht (n) : 0 < t n := by unfold t; positivity
  have hle (n) : |t n| ≤ 1 := by
    rw [abs_of_pos (ht n)]
    exact (div_le_one (by positivity)).mpr (by simp)
  choose T hT using fun n => H δ hp hl (t n) (ht n)
  obtain ⟨P,hP,φ,hφ,hlim⟩ := matrixPOVMApproximable_isCompact.tendsto_subseq
    (x := fun n => (T n).moments) (fun n => (hT n).1)
  have ht0 : Tendsto (t ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have ha := S.power_tests (T ∘ φ) (fun n => (hT (φ n)).2.1)
    (location_injective zero_lt_one le_rfl) (t ∘ φ) (fun n => (ht (φ n)).ne')
    (fun n => hle (φ n)) ht0 (fun n => (hT (φ n)).2.2.1)
  have hb := S.power_tests (T ∘ φ) (fun n => (hT (φ n)).2.1)
    (location_injective hp (hl.trans (by norm_num : (1:ℝ)/2 < 1)).le)
    (fun n => -t (φ n)) (fun n => neg_ne_zero.mpr (ht (φ n)).ne')
    (fun n => by rw [abs_neg]; exact hle _) (by simpa using ht0.neg) (fun n => (hT (φ n)).2.2.2)
  have hz : (fun n => S.variation ((T ∘ φ) n) (-t (φ n))) =
      -(fun n => S.variation ((T ∘ φ) n) ((t ∘ φ) n)) := by
    funext n u
    simp [Trial.variation,div_neg,neg_mul,neg_div]
  rw [hz] at hb
  refine ⟨P,hP,?_⟩
  rw [← he]
  exact extract_rows hp (hl.trans (by norm_num : (1:ℝ)/2 < 1)).le _ _ _
    (hlim.sub tendsto_const_nhds) ha hb (fun u v => by
      simp only [Pi.sub_apply,matrixPOVMApproximable_symmetric hP u v,S.moments_symm u v])

/-- A comparison for the two spectral perturbations yields the first
limit for every repeated POVM. -/
theorem first_transfer_of_matches
    (H : ∀ {n : ℕ} [NeZero n] (S : Trial (Index n)), ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      ∀ t : ℝ, 0 < t → ∃ T, Matches S T δ t) : FirstLimitTransfer := by
  intro n _ A _ _ _ τ hn ht T hp hs
  obtain ⟨B,b,p,r,ρ,G,P,hρ,htr,hG,hg,hP,hS,hO,hpair⟩ := encoded_tuple τ hn ht T hp hs
  let S : Trial (Index n) := @Trial.mk _ _ B b p r ρ hρ htr G hG hg P hP hS hO
  exact first_limit_of_matches _ S (funext fun i => funext fun j => hpair i j) (H S)

end SynchronousBinary.Tsirelson.Recovery
