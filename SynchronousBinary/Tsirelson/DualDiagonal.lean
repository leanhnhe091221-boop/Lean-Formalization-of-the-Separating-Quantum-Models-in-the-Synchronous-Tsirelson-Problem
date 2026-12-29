import SynchronousBinary.Tsirelson.DualJets

/-! §16.3. The further ultraproduct in the proof can be realized as a
single matrix ultraproduct. Take finite tests through degree n and select
one coordinate before passing to the next test. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open Response Filter

open MatrixAnalysis Topology AppendixB
local notation "U" => (hyperfilter ℕ : Filter ℕ)

variable (p : Rank) (κ : Ix → ℝ) (F : EntryForm) (L : ℕ → ℝ) (R : ℝ)

/-- A first and second coefficient pair measured in one matrix limit. -/
def Realized (x y : ℝ) : Prop :=
  ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Y : Physical (Limit d)),
    IsSelfAdjoint Y ∧ (∑ i, Y i i) = 0 ∧ (∀ k, law (targetTrace d hd) Y k = L k) ∧
    slope p κ (targetTrace d hd) Y = x ∧ curvature F (targetTrace d hd) Y = y

def BoundedPair (x y : ℝ) : Prop :=
  ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (Y : Physical (Limit d)),
    IsSelfAdjoint Y ∧ (∑ i, Y i i) = 0 ∧ (∀ k, law (targetTrace d hd) Y k = L k) ∧
    slope p κ (targetTrace d hd) Y = x ∧ curvature F (targetTrace d hd) Y = y ∧
    ∀ i j, ‖matrixLeftRepresentation d hd (hyperfilter ℕ) (Y i j)‖ ≤ R

theorem finite_pair {x y : ℝ} (hR : 0 ≤ R) (h : BoundedPair p κ F L R x y)
    (m : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ (n : ℕ) (_ : 0 < n) (Y : Physical (CMatrix n)),
      (∀ i j, matrixOpNorm (Y i j) ≤ 2 * R) ∧
      (∀ r, |defect normalizedTrace Y r| < ε) ∧
      (∀ k : ℕ, k ≤ m → |law normalizedTrace Y k - L k| < ε) ∧
      |slope p κ normalizedTrace Y - x| < ε ∧ |curvature F normalizedTrace Y - y| < ε := by
  obtain ⟨d,hd,Y,hy,hs,hl,rfl,rfl,hb⟩ := h
  choose A hA hq using fun i j =>
    exists_matrixRepresentative_bounded d hd (hyperfilter ℕ) (Y i j) R hR (hb i j)
  let B : Yseq d := Matrix.of A
  have eq : quotient d B = Y := by ext i j; exact hq i j
  have hr (r) : ∀ᶠ l in U, |defect normalizedTrace (coord d B l) r| < ε := by
    have ht := defect_tendsto d hd B r
    rw [eq, (defect_zero d hd Y).mpr ⟨hy,hs⟩ r] at ht
    simpa only [Real.dist_eq,sub_zero] using Metric.tendsto_nhds.mp ht ε he
  have hp (k : Fin (m+1)) :
      ∀ᶠ l in U, |law normalizedTrace (coord d B l) k.val - L k.val| < ε := by
    have ht := law_tendsto d hd B k.val
    rw [eq,hl] at ht
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp ht ε he
  have hx := slope_tendsto d hd p κ B
  have hy' := curvature_tendsto d hd F B
  rw [eq] at hx hy'
  obtain ⟨l,hr',hp',hx',hy''⟩ := ((eventually_all.mpr hr).and
    ((eventually_all.mpr hp).and ((Metric.tendsto_nhds.mp hx ε he).and
      (Metric.tendsto_nhds.mp hy' ε he)))).exists
  exact ⟨d l,hd l,coord d B l, fun i j => hA i j l, hr',
    fun k hk => hp' ⟨k, Nat.lt_succ_of_le hk⟩,
    by simpa only [Real.dist_eq] using hx', by simpa only [Real.dist_eq] using hy''⟩

theorem close_limit {f g ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) {x : ℝ}
    (h : Tendsto f U (𝓝 x)) (hc : ∀ᶠ n in atTop, |g n - f n| < ε n) :
    Tendsto g U (𝓝 x) := by
  apply h.congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (he.mono_left Nat.hyperfilter_le_atTop)
  filter_upwards [hc.filter_mono Nat.hyperfilter_le_atTop] with n hn
  rw [Real.dist_eq,abs_sub_comm]
  exact hn.le

theorem diagonal_pair {x y : ℕ → ℝ} (hR : 0 ≤ R)
    (h : ∀ n, BoundedPair p κ F L R (x n) (y n)) :
    ∃ a b, Realized p κ F L a b ∧ Tendsto x U (𝓝 a) ∧ Tendsto y U (𝓝 b) := by
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose d hd Z hb hr hp hx hy using fun n =>
    finite_pair p κ F L R hR (h n) n (ε n) (by unfold ε; positivity)
  let A : Yseq d := Matrix.of fun i j =>
    ⟨fun n => Z n i j, 2 * R, by positivity, fun n => hb n i j⟩
  let Y := quotient d A
  have hr' : ∀ r, defect (targetTrace d hd) Y r = 0 := by
    intro r
    apply tendsto_nhds_unique (defect_tendsto d hd A r)
    apply close_limit he tendsto_const_nhds
    refine Eventually.of_forall fun n => ?_
    rw [sub_zero]
    exact hr n r
  have hp' (k) : law (targetTrace d hd) Y k = L k := by
    apply tendsto_nhds_unique (law_tendsto d hd A k)
    apply close_limit he tendsto_const_nhds
    filter_upwards [eventually_ge_atTop k] with n hn
    exact hp n k hn
  obtain ⟨hs,hz⟩ := (defect_zero d hd Y).mp hr'
  refine ⟨_,_,⟨d,hd,Y,hs,hz,hp',rfl,rfl⟩,?_,?_⟩
  · apply close_limit he (slope_tendsto d hd p κ A)
    exact Eventually.of_forall fun n => by rw [abs_sub_comm]; exact hx n
  · apply close_limit he (curvature_tendsto d hd F A)
    exact Eventually.of_forall fun n => by rw [abs_sub_comm]; exact hy n

end SynchronousBinary.Tsirelson.Dual.Clusters
