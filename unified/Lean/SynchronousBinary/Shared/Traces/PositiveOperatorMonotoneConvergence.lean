import SynchronousBinary.Shared.Traces.PositiveOperatorStrongBounds

/-! Bounded increasing nets of positive operators converge strongly. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
noncomputable section
namespace SynchronousBinary.PositiveOperator
open scoped ComplexOrder Topology
open Filter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]

theorem monotone_pointwise_cauchy (T : ι → H →L[ℂ] H) (hT : ∀ i, 0≤T i)
    (hm : Monotone T) (C : ℝ) (hC : 0≤C) (hb : ∀ i, ‖T i‖≤C) (x : H) :
    Cauchy (Filter.map (fun i => T i x) atTop) := by
  let q : ι → ℝ := fun i => (inner ℂ x (T i x)).re
  have hq : Monotone q := fun i j hij => quadratic_mono (hm hij) x
  have hqb : BddAbove (Set.range q) :=
    ⟨C*‖x‖^2,fun _ ⟨i,hi⟩ => hi ▸ quadratic_le_norm_bound (T i) C (hb i) x⟩
  have hlim := tendsto_atTop_ciSup hq hqb
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,?_⟩
  intro ε hε
  let δ := (ε/2)^2/(C+1)
  have hδ : 0<δ := div_pos (sq_pos_of_pos (half_pos hε)) (by linarith)
  obtain ⟨i₀,hi₀⟩ := (hlim.eventually (Metric.ball_mem_nhds _ hδ)).exists
  have hgap : (⨆ i, q i)-q i₀<δ := by
    have hh : |q i₀-(⨆ i, q i)|<δ := by simpa only [Metric.mem_ball,Real.dist_eq] using hi₀
    linarith [(abs_lt.mp hh).1]
  have hnear (j : ι) (hj : i₀≤j) : dist (T j x) (T i₀ x)<ε/2 := by
    let D := T j-T i₀
    have hD : 0≤D := sub_nonneg.mpr (hm hj)
    have hDn : ‖D‖≤C :=
      (CStarAlgebra.norm_le_norm_of_nonneg_of_le hD (sub_le_self _ (hT i₀))).trans (hb j)
    have hdq : 0≤q j-q i₀ := sub_nonneg.mpr (hq hj)
    have hdqlt : q j-q i₀<δ := lt_of_le_of_lt (sub_le_sub_right (le_ciSup hqb j) _) hgap
    have hs := norm_sq_le_quadratic D hD x
    have he : (inner ℂ x (D x)).re=q j-q i₀ := by
      simp only [D,q,sub_apply,inner_sub_right,Complex.sub_re]
    rw [he] at hs
    have hsmall : ‖D x‖^2<(ε/2)^2 := calc
      _ ≤ ‖D‖*(q j-q i₀) := hs
      _ ≤ (C+1)*(q j-q i₀) := mul_le_mul_of_nonneg_right (hDn.trans (by linarith)) hdq
      _ < (C+1)*δ := mul_lt_mul_of_pos_left hdqlt (by linarith)
      _ = (ε/2)^2 := by dsimp [δ]; field_simp
    rw [dist_eq_norm]
    change ‖D x‖<ε/2
    nlinarith [norm_nonneg (D x)]
  refine ⟨(fun i => T i x) '' Set.Ici i₀,?_,?_⟩
  · exact Filter.mem_map.mpr (eventually_atTop.mpr ⟨i₀,fun j hj => ⟨j,hj,rfl⟩⟩)
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    have hd := dist_triangle (T i x) (T i₀ x) (T j x)
    have hj' := hnear j hj
    rw [dist_comm (T j x)] at hj'
    linarith [hnear i hi]

theorem exists_monotone_strong_limit (T : ι → H →L[ℂ] H) (hT : ∀ i, 0≤T i)
    (hm : Monotone T) (C : ℝ) (hC : 0≤C) (hb : ∀ i, ‖T i‖≤C) :
    ∃ S : H →L[ℂ] H, ∀ x, Tendsto (fun i => T i x) atTop (𝓝 (S x)) := by
  choose f hf using fun x => cauchy_map_iff_exists_tendsto.mp
    (monotone_pointwise_cauchy T hT hm C hC hb x)
  have hbounded : Bornology.IsBounded (Set.range T) :=
    (isBounded_iff_forall_norm_le).mpr ⟨C,fun _ ⟨i,hi⟩ => hi ▸ hb i⟩
  exact ⟨ContinuousLinearMap.ofTendstoOfBoundedRange f T (tendsto_pi_nhds.mpr hf) hbounded,hf⟩

end SynchronousBinary.PositiveOperator
