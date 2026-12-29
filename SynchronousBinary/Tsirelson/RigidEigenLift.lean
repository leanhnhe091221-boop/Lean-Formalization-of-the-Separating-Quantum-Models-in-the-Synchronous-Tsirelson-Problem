import SynchronousBinary.Tsirelson.BandAnalyticEigen
import SynchronousBinary.Tsirelson.RigidBranch
import SynchronousBinary.Tsirelson.AppendixALabels

/-! Analytic orthogonal rotation of the case-I field at its diagonal point.
The characteristic root labels are retained, including their order. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Rigid
open Matrix Filter Topology AppendixA SynchronousBinary.Tsirelson.Word
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {x : GapVector} {K : GapVector → Mat n}
  {r : GapVector → Site n → ℝ}

private def rowsToColumns (n : ℕ) : Band.Family (2*n+1) →ₗ[ℝ] Mat n where
  toFun v := Matrix.of fun i j => v j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma orthogonal_rotation (hK : ∀ i j, AnalyticAt ℝ (fun y => K y i j) x)
    (hs : ∀ y, (K y).IsSymm) (hdiag : K x = diagonal (r x))
    (hi : Function.Injective (r x)) (hr : ContinuousAt r x)
    (hc : ∀ᶠ y in 𝓝 x, ∀ i, (K y).charpoly.eval (r y i) = 0) :
    ∃ U : GapVector → Mat n, U x = 1 ∧ AnalyticAt ℝ U x ∧
      ∀ᶠ y in 𝓝 x, (U y)ᵀ * U y = 1 ∧ K y * U y = U y * diagonal (r y) := by
  let w : Band.Family (2*n+1) := fun i j => if i = j then 1 else 0
  have hw : Band.OrthoRows w := by
    intro i j
    simp only [w,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    simp [eq_comm]
  have he (i) : Band.Eig (K x) (r x i) (w i) := by
    intro j
    rw [hdiag]
    simp only [w,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,diagonal_apply]
    by_cases hij : i = j
    · subst j; simp
    simp [hij,Ne.symm hij]
  obtain ⟨e,v,he₀,hv₀,ha,hv,hd⟩ :=
    Band.analytic_eigenbasis_of_entries (A := K) (x := x) hK (hs _) w _ hi hw he
  let U := fun y => rowsToColumns n (v y)
  have hu (y) (i j : Site n) : U y i j = v y j i := rfl
  refine ⟨U,?_,((rowsToColumns n).toContinuousLinearMap.analyticAt _).comp hv,?_⟩
  · ext i j
    simp [hu,hv₀,w,Matrix.one_apply,eq_comm]
  have hne : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → r y i ≠ e y j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · simp [hij]
    have h : r x i - e x j ≠ 0 := by rw [he₀]; exact sub_ne_zero.mpr (hi.ne hij)
    filter_upwards [((tendsto_pi_nhds.mp hr.tendsto i).sub
      (tendsto_pi_nhds.mp ha.continuousAt.tendsto j)).eventually_ne h] with y hy _
    exact sub_ne_zero.mp hy
  filter_upwards [hd,hne,hc] with y hy hsep hr'
  obtain ⟨_,ho,hev⟩ := hy (hs y)
  have hU : (U y)ᵀ * U y = 1 := by
    ext i j
    simpa only [Matrix.mul_apply,transpose_apply,hu,one_apply] using ho i j
  have hev' : K y * U y = U y * diagonal (e y) := by
    ext i j
    rw [Matrix.mul_apply,mul_diagonal,hu,mul_comm (v y j i)]
    simp only [hu]
    exact hev j i
  have hchar : (K y).charpoly = (diagonal (e y)).charpoly := by
    have hV : U y * (U y)ᵀ = 1 := mul_eq_one_comm.mp hU
    calc
      _ = ((K y * U y) * (U y)ᵀ).charpoly := by rw [Matrix.mul_assoc,hV,Matrix.mul_one]
      _ = _ := by
        rw [hev', Matrix.charpoly_mul_comm,← Matrix.mul_assoc,hU,Matrix.one_mul]
  have heq : r y = e y := by
    funext i
    have hr₁ := hr' i
    rw [hchar,Matrix.charpoly_diagonal] at hr₁
    have h : ∃ j, r y i = e y j := by
      simpa [Polynomial.eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero] using hr₁
    obtain ⟨j,hj⟩ := h
    have hij : i = j := by_contra fun ne => hsep i j ne hj
    subst j; exact hj
  rw [heq]
  exact ⟨hU, hev'⟩

end SynchronousBinary.Tsirelson.Rigid
