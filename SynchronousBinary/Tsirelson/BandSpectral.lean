import SynchronousBinary.Tsirelson.BandHessian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Sequences

/-! Finite real spectral estimates for §13 and the quasimodes in §14. -/
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology Matrix
open scoped RealInnerProductSpace
variable {d : ℕ}

abbrev Family (d : ℕ) := Fin d → Fin d → ℝ

def OrthoRows (v : Family d) : Prop :=
  ∀ i j, ∑ k, v i k * v j k = if i = j then 1 else 0

def Eig (K : Mat d) (E : ℝ) (x : Fin d → ℝ) : Prop :=
  ∀ j, ∑ k, K j k * x k = E * x j

theorem OrthoRows.cols {v : Family d} (hv : OrthoRows v) :
    OrthoRows fun i j => v j i := by
  let M : Mat d := Matrix.of v
  have hm : M * M.transpose = 1 := by
    ext i j
    simpa only [mul_apply,transpose_apply,one_apply,of_apply,M] using hv i j
  have hn : M.transpose * M = 1 := mul_eq_one_comm.mp hm
  intro i j
  simpa only [mul_apply,transpose_apply,one_apply,of_apply,M] using
    congrArg (fun A : Mat d => A i j) hn

theorem real_diagonalization {K : Mat d} (hs : K.IsSymm) :
    ∃ (v : Family d) (e : Fin d → ℝ), OrthoRows v ∧ ∀ i, Eig K (e i) (v i) := by
  let h := isHermitian_iff_isSymm.mpr hs
  refine ⟨fun i => (h.eigenvectorBasis i).ofLp,h.eigenvalues,?_,?_⟩
  · intro i j
    have he := orthonormal_iff_ite.mp h.eigenvectorBasis.orthonormal j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at he
    simpa [dotProduct,eq_comm] using he
  · intro i j
    exact congrFun (h.mulVec_eigenvectorBasis i) j

theorem OrthoRows.expand {v : Family d} (hv : OrthoRows v)
    (x : Fin d → ℝ) (k : Fin d) : ∑ i, (∑ j, v i j * x j) * v i k = x k := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (j : Fin d) : ∑ i, v i j * x j * v i k = (if j=k then 1 else 0) * x j := by
    rw [← hv.cols j k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp [h]

theorem OrthoRows.parseval {v : Family d} (hv : OrthoRows v)
    (x : Fin d → ℝ) : ∑ i, (∑ j, v i j * x j)^2 = ∑ j, x j ^ 2 := by
  simp only [sq]
  conv_lhs => arg 2; ext i; rw [Finset.mul_sum]
  simp only [← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,hv.expand]

theorem OrthoRows.unit {v : Family d} (hv : OrthoRows v) (i : Fin d) :
    ∑ j, v i j ^ 2 = 1 := by simpa only [sq,if_true] using hv i i

theorem Eig.swap {K : Mat d} (hs : K.IsSymm) {e : ℝ} {u : Fin d → ℝ}
    (he : Eig K e u) (x : Fin d → ℝ) :
    ∑ j, u j * (∑ k, K j k * x k) = e * ∑ k, u k * x k := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc,← he k,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [hs.apply j k]; ring

def residual (K : Mat d) (e : ℝ) (x : Fin d → ℝ) (i : Fin d) :=
  (∑ j, K i j * x j) - e * x i

theorem spectral_distance {K : Mat d} (hs : K.IsSymm) {e : Fin d → ℝ} {v : Family d}
    (hv : OrthoRows v) (he : ∀ i, Eig K (e i) (v i)) (t : ℝ) (x : Fin d → ℝ)
    (i : Fin d) (hi : ∀ j, (e i - t)^2 ≤ (e j - t)^2) :
    (e i - t)^2 * ∑ j, x j ^ 2 ≤ ∑ j, residual K t x j ^ 2 := by
  rw [← hv.parseval,← hv.parseval (residual K t x),Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h : ∑ k, v j k * residual K t x k = (e j - t) * ∑ k, v j k * x k := by
    simp only [residual,mul_sub,Finset.sum_sub_distrib,(he j).swap hs x,sub_mul]
    simp [Finset.mul_sum, mul_left_comm (v j _) t]
  rw [h,mul_pow]
  exact mul_le_mul_of_nonneg_right (hi j) (sq_nonneg _)


theorem simple_oriented {K : Mat d} (hs : K.IsSymm) {v : Family d} {e : Fin d → ℝ}
    (hi : Function.Injective e) (ho : OrthoRows v) (he : ∀ i, Eig K (e i) (v i))
    (i : Fin d) (x : Fin d → ℝ) (hx : Eig K (e i) x)
    (hn : ∑ j, x j ^ 2 = 1) (hp : 0 ≤ ∑ j, v i j * x j) : x = v i := by
  have hz (l : Fin d) (hl : l ≠ i) : ∑ j, v l j * x j = 0 := by
    have h := (he l).swap hs x
    simp only [hx _,mul_left_comm (v l _) (e i),← Finset.mul_sum] at h
    exact (mul_eq_zero.mp (show (e i - e l) * ∑ j, v l j * x j = 0 by rw [sub_mul,h,sub_self])).resolve_left
      (sub_ne_zero.mpr (hi.ne hl.symm))
  have hu := ho.parseval x
  rw [Finset.sum_eq_single i (fun l _ hl => by rw [hz l hl]; norm_num)
    (by simp),hn] at hu
  have hp' : (∑ j, v i j * x j) = 1 := by nlinarith
  funext k
  have H := ho.expand x k
  rw [Finset.sum_eq_single i (fun l _ hl => by rw [hz l hl,zero_mul]) (by simp),
    hp',one_mul] at H
  exact H.symm


theorem orient {K : Mat d} {v : Family d} {e : Fin d → ℝ}
    (ho : OrthoRows v) (he : ∀ i, Eig K (e i) (v i)) (u : Family d) :
    ∃ w : Family d, OrthoRows w ∧ (∀ i, Eig K (e i) (w i)) ∧
      ∀ i, 0 ≤ ∑ j, u i j * w i j := by
  let s (i : Fin d) : ℝ := if 0 ≤ ∑ j, u i j * v i j then 1 else -1
  refine ⟨fun i j => s i * v i j,?_,?_,?_⟩
  · intro i j
    simp only [mul_mul_mul_comm (s i) _ (s j),← Finset.mul_sum,ho i j]
    by_cases h : i = j
    · subst j
      simp only [s,if_true]
      split <;> norm_num
    · simp [h]
  · intro i j
    rw [mul_left_comm (e i),← he i j,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro i
    simp only [mul_left_comm (u i _) (s i),← Finset.mul_sum]
    unfold s
    split <;> linarith


theorem zero_of_square {x : ℕ → ℝ} (h : Tendsto (fun n => (x n)^2) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  have hl := h.sqrt
  simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at hl
  exact (show Tendsto (fun n => -|x n|) atTop (𝓝 0) by simpa using hl.neg).squeeze hl
    (fun _ => neg_abs_le _) (fun _ => le_abs_self _)

theorem match_eigenvalues (K : Mat d) (v : Family d) (e : Fin d → ℝ)
    (ho : OrthoRows v) (he : ∀ i, Eig K (e i) (v i))
    (S : ℕ → Mat d) (hs : ∀ n, (S n).IsSymm) (hl : Tendsto S atTop (𝓝 K))
    (u : ℕ → Family d) (a : ℕ → Fin d → ℝ) (hu : ∀ n, OrthoRows (u n))
    (ha : ∀ n i, Eig (S n) (a n i) (u n i)) :
    ∃ f : ℕ → Fin d → Fin d, Tendsto (fun n i => a n (f n i)) atTop (𝓝 e) := by
  have h (n : ℕ) (i : Fin d) :
      ∃ j, ∀ k, (a n j - e i)^2 ≤ (a n k - e i)^2 := by
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun j => (a n j - e i)^2)
      ⟨i,Finset.mem_univ _⟩
    exact ⟨j,fun k => hj _ (Finset.mem_univ k)⟩
  choose f hf using h
  refine ⟨f,tendsto_pi_nhds.mpr fun i => ?_⟩
  have hr : Continuous (fun A : Mat d => ∑ j, (residual A (e i) (v i) j)^2) := by
    unfold residual
    fun_prop
  have hR := (hr.tendsto K).comp hl
  have heq : (∑ j, (residual K (e i) (v i) j)^2) = 0 := by
    simp only [residual,he i _,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,Finset.sum_const_zero]
  rw [heq] at hR
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply zero_of_square
  refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hR
  simpa only [ho.unit i,mul_one,Real.norm_eq_abs,sq_abs,Function.comp_apply] using
    spectral_distance (hs n) (hu n) (ha n) (e i) (v i) (f n i) (hf n i)

theorem injective_eventually {α : Type*} [Finite α] {a : ℕ → α → ℝ} {e : α → ℝ}
    (he : Function.Injective e) (ha : Tendsto a atTop (𝓝 e)) :
    ∀ᶠ n in atTop, Function.Injective (a n) := by
  have h : ∀ᶠ n in atTop, ∀ i j, i ≠ j → a n i ≠ a n j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hn : i = j
    · simp [hn]
    · filter_upwards [((tendsto_pi_nhds.mp ha i).sub (tendsto_pi_nhds.mp ha j)).eventually_ne
        (sub_ne_zero.mpr (he.ne hn))] with n h
      exact fun _ => sub_ne_zero.mp h
  filter_upwards [h] with n hn
  exact fun i j hij => by_contra fun h => hn _ _ h hij

theorem unit_bound {x : Fin d → ℝ} (hx : ∑ i, x i ^ 2 = 1) (i : Fin d) :
    -1 ≤ x i ∧ x i ≤ 1 := by
  have h : x i ^ 2 ≤ 1 := le_trans (Finset.single_le_sum (f := fun i => x i ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hx.le
  rw [← abs_le]
  nlinarith [sq_abs (x i)]


theorem matched_subseq (K : Mat d) (v : Family d) (e : Fin d → ℝ)
    (hi : Function.Injective e) (ho : OrthoRows v) (he : ∀ i, Eig K (e i) (v i))
    (S : ℕ → Mat d) (hs : ∀ n, (S n).IsSymm) (hl : Tendsto S atTop (𝓝 K)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (w : ℕ → Family d) (r : ℕ → Fin d → ℝ),
      Tendsto r atTop (𝓝 e) ∧ (∀ n, Function.Injective (r n)) ∧
      (∀ n, OrthoRows (w n)) ∧ (∀ n i, Eig (S (φ n)) (r n i) (w n i)) ∧
      (∀ n i, 0 ≤ ∑ j, v i j * w n i j) := by
  choose u a hu ha using fun n => real_diagonalization (hs n)
  obtain ⟨f,hf⟩ := match_eigenvalues K v e ho he S hs hl u a hu ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 (injective_eventually hi hf)
  let φ n := N + n
  have hφ : StrictMono φ := fun _ _ h => Nat.add_lt_add_left h N
  let r n i := a (φ n) (f (φ n) i)
  have hr n : Function.Injective (r n) := hN _ (Nat.le_add_right N n)
  have H n : OrthoRows (fun i => u (φ n) (f (φ n) i)) := by
    intro i j
    rw [hu (φ n)]
    have hfi : Function.Injective (f (φ n)) := fun _ _ h => hr n (congrArg (a (φ n)) h)
    simp only [hfi.eq_iff]
  choose w hw hw' hpos using fun n => orient (H n) (fun i => ha (φ n) (f (φ n) i)) v
  exact ⟨φ,hφ,w,r,hf.comp hφ.tendsto_atTop,hr,hw,hw',hpos⟩


theorem simple_subseq (K : Mat d) (v : Fin d → Fin d → ℝ) (e : Fin d → ℝ)
    (hi : Function.Injective e) (ho : ∀ i j, ∑ k, v i k * v j k = if i = j then 1 else 0)
    (he : ∀ i j, ∑ k, K j k * v i k = e i * v i j)
    (S : ℕ → Mat d) (hs : ∀ n, (S n).IsSymm) (hl : Tendsto S atTop (𝓝 K)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (w : ℕ → Fin d → Fin d → ℝ) (r : ℕ → Fin d → ℝ),
      Tendsto w atTop (𝓝 v) ∧ Tendsto r atTop (𝓝 e) ∧ (∀ n, Function.Injective (r n)) ∧
      (∀ n i j, ∑ k, w n i k * w n j k = if i = j then 1 else 0) ∧
      (∀ n i j, ∑ k, S (φ n) j k * w n i k = r n i * w n i j) := by
  obtain ⟨φ,hφ,w,r,hr,hr',hw,hw',hpos⟩ := matched_subseq K v e hi ho he S hs hl
  have hmem n : w n ∈ Set.Icc (fun _ _ => (-1:ℝ)) (fun _ _ => 1) :=
    ⟨fun i j => (unit_bound ((hw n).unit i) j).1,fun i j => (unit_bound ((hw n).unit i) j).2⟩
  obtain ⟨x,_,ψ,hψ,hx⟩ := isCompact_Icc.tendsto_subseq (x := w) hmem
  have hθ := hφ.comp hψ
  refine ⟨φ ∘ ψ,hθ,w ∘ ψ,r ∘ ψ,?_,hr.comp hψ.tendsto_atTop,
    fun n => hr' _,fun n => hw _,fun n => hw' _⟩
  have hM (i j : Fin d) : Continuous (fun A : Mat d => A i j) := by fun_prop
  have hk : K.IsSymm := by
    ext i j
    exact tendsto_nhds_unique (((hM j i).tendsto K).comp hl)
      ((((hM i j).tendsto K).comp hl).congr' (.of_forall fun n => ((hs n).apply i j).symm))
  have hX : x = v := by
    funext i
    have hxi (j : Fin d) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hx i) j
    apply simple_oriented hk hi ho he i
    · intro j
      refine tendsto_nhds_unique
        (tendsto_finsetSum _ fun k _ => ((((hM j k).tendsto K).comp hl).comp
          hθ.tendsto_atTop).mul (hxi k))
        ((((tendsto_pi_nhds.mp hr i).comp hψ.tendsto_atTop).mul (hxi j)).congr'
          (.of_forall fun n => ?_))
      exact (hw' (ψ n) i j).symm
    · exact tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => (hxi j).pow 2)
        (tendsto_const_nhds.congr' (.of_forall fun n => ((hw (ψ n)).unit i).symm))
    · exact ge_of_tendsto' (tendsto_finsetSum _ fun j _ => (hxi j).const_mul (v i j))
        fun n => hpos (ψ n) i
  rwa [← hX]

end SynchronousBinary.Tsirelson.Band

