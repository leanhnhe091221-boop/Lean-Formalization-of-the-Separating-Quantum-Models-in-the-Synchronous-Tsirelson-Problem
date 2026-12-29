import SynchronousBinary.Tsirelson.BandOperators
import SynchronousBinary.MatrixMomentConvexity
import SynchronousBinary.SixCountableRows
import SynchronousBinary.TraceFiniteness

/-! §15.2. Record a positive-part maximizer at every spectral cut. Only
countably many cuts need to be realized in the single limit algebra. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Band
open MatrixAnalysis Six Filter Topology MeasureTheory
open scoped ComplexOrder CStarAlgebra

theorem hull_convex (ι : Type) : Convex ℝ (matrixHull ι) := by
  intro x hx y hy a b ha hb hab
  have hb' : b=1-a := by linarith
  let S := {m : Moments ι | MatrixRealizable m}
  let f (p : Moments ι × Moments ι) := a • p.1 + b • p.2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hxy : (x,y) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hx,hy⟩
  have h := mem_closure_image hf.continuousAt hxy
  apply (closure_minimal (t := matrixHull ι) ?_ isClosed_closure) h
  rintro _ ⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩
  let t (n : ℕ) := (⌊a*(2 : ℝ)^n⌋₊ : ℝ)/(2 : ℝ)^n
  have ht : Tendsto t atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hm (n : ℕ) : ⌊a*(2 : ℝ)^n⌋₊ ≤ 2^n := by
    apply Nat.floor_le_of_le
    simpa using mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith) (by positivity : 0 ≤ (2 : ℝ)^n)
  change a • p + b • q ∈ matrixHull ι
  rw [hb']
  refine isClosed_closure.mem_of_tendsto
    (show Tendsto (fun n => t n • p + (1-t n) • q) atTop (𝓝 (a • p + (1-a) • q)) from
      (ht.smul_const p).add ((tendsto_const_nhds.sub ht).smul_const q)) ?_
  exact Eventually.of_forall fun n => subset_closure (matrixRealizable_dyadic hp hq n _ (hm n))

theorem moment_in_hull {ι : Type} (z : System) (hz : z ∈ matrixLimits)
    (Q : ι → z.2.algebra.toStarSubalgebra) (hq : ∀ i, IsStarProjection (Q i)) :
    (fun i j => (z.2.trace (Q i * Q j)).re) ∈ matrixHull ι := by
  obtain ⟨d,hd,F,hF⟩ := hz
  let U := hyperfilter ℕ
  choose P hP hquot using fun i => matrixQuotient_projection_lift d (U : Filter ℕ)
    (F.symm (Q i)) ((hq i).map F.symm.toStarAlgHom)
  let v (n : ℕ) := matrixMoments (fun i => (P i).val n)
  have hv (n : ℕ) : MatrixRealizable (v n) :=
    ⟨d n,hd n,fun i => (P i).val n,fun i =>
      ⟨(hP i n).isIdempotentElem.eq,(hP i n).isSelfAdjoint.star_eq⟩,rfl⟩
  refine mem_closure_of_tendsto (f := v) (b := (U : Filter ℕ)) (s := {m : Moments ι | MatrixRealizable m}) ?_ (.of_forall hv)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (matrixSequenceUltratrace_tendsto d hd U (P i*P j))
  rw [← matrixUltratrace_mk d hd U (P i*P j),map_mul,hquot,hquot,← hF,
    map_mul,F.apply_symm_apply,F.apply_symm_apply] at ht
  convert ht using 1
  funext n
  exact (Complex.div_natCast_re ..).symm

abbrev Label := Fin 4 ⊕ Interval
abbrev Data := Moments Label

def entry (i j : Label) : Data →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Label => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Label => Label → ℝ) i)

def central (m : Data) := fun i j : Fin 4 => m (.inl i) (.inl j)

def second : Data →L[ℝ] ℝ := ∑ i : Fin 4, ∑ j : Fin 4, entry (.inl i) (.inl j)

def value (y : Interval) : Data →L[ℝ] ℝ :=
  (∑ i : Fin 4, entry (.inr y) (.inl i)) - (y:ℝ) • entry (.inr y) (.inr y)

def objective (C : Moments (Fin 4)) (b : Fin 4 → ℝ) : Data →L[ℝ] ℝ :=
  (∑ i, ∑ j, C i j • entry (.inl i) (.inl j)) + ∑ i, b i • entry (.inl i) (.inl i)

theorem second_eq (m : Data) (z : System) (he : central m = z.1) :
    second m = (z.2.trace (sumOp z ^ 2)).re := by
  have e (i j) : entry (.inl i) (.inl j) m =
      (z.2.trace (z.2.projections i * z.2.projections j)).re :=
    (congrFun (congrFun he i) j).trans (z.2.moments i j)
  simp only [second,sum_apply,e,sumOp,sq,Finset.sum_mul,Finset.mul_sum,
    map_sum,Complex.re_sum]
  rw [Finset.sum_comm]

theorem objective_eq (C : Moments (Fin 4)) (b : Fin 4 → ℝ) (m : Data) (z : System)
    (he : central m = z.1) : objective C b m = cost C b z := by
  have e (i j) : entry (.inl i) (.inl j) m =
      (z.2.trace (z.2.projections i * z.2.projections j)).re :=
    (congrFun (congrFun he i) j).trans (z.2.moments i j)
  have ee (i) : entry (.inl i) (.inl i) m = (z.2.trace (z.2.projections i)).re := by
    rw [e,(z.2.isProjection i).isIdempotentElem.eq]
  simp only [objective,cost,add_apply,sum_apply,
    smul_apply,smul_eq_mul,ee,e]

theorem value_eq (m : Data) (z : System) (y : Interval) (Q : z.2.algebra.toStarSubalgebra)
    (hq : IsStarProjection Q)
    (ha : ∀ i, m (.inr y) (.inl i) = (z.2.trace (Q * z.2.projections i)).re)
    (hb : m (.inr y) (.inr y) = (z.2.trace (Q * Q)).re) :
    value y m = (z.2.trace (Q * (sumOp z - (y:ℝ) • (1:z.2.algebra.toStarSubalgebra)))).re := by
  rw [hq.isIdempotentElem.eq] at hb
  simp only [value,sub_apply,sum_apply,
    smul_apply,smul_eq_mul]
  change (∑ i, m (.inr y) (.inl i)) - (y:ℝ)*m (.inr y) (.inr y) = _
  rw [hb,mul_sub,mul_smul_comm,mul_one,← Complex.coe_smul,map_sub,map_smul,smul_eq_mul,
    Complex.sub_re,Complex.re_ofReal_mul]
  simp only [sumOp,Finset.mul_sum,map_sum,Complex.re_sum,ha]

def marked : Set Data :=
  {m | m ∈ matrixHull Label ∧ ∃ z ∈ matrixLimits, central m = z.1 ∧
    ∀ y, value y m = calls (law z) y}

theorem mark_system (z : System) (hz : z ∈ matrixLimits) :
    ∃ m ∈ marked, central m = z.1 ∧ ∀ y, value y m = calls (law z) y := by
  choose Q hq he _ using fun y : Interval => TracialPositivePart.positive_part_trace_maximum
    z.2.algebra z.2.trace z.2.cyclic (sumOp z - (y:ℝ) • (1:z.2.algebra.toStarSubalgebra))
    ((sum_nonneg z).isSelfAdjoint.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)))
  let P : Label → z.2.algebra.toStarSubalgebra := Sum.elim z.2.projections Q
  have hp : ∀ i, IsStarProjection (P i) := by
    rintro (i|y)
    · exact z.2.isProjection i
    · exact hq y
  let m : Data := fun i j => (z.2.trace (P i * P j)).re
  have hm : central m = z.1 := funext fun i => funext fun j => (z.2.moments i j).symm
  have hval (y : Interval) : value y m = calls (law z) y := by
    rw [value_eq m z y (Q y) (hq y) (fun _ => rfl) rfl,he,calls,law_hinge]
  exact ⟨m,⟨moment_in_hull z hz P hp,z,hz,hm,hval⟩,hm,hval⟩

def enlarged := closure (convexHull ℝ marked)

theorem enlarged_subset : enlarged ⊆ matrixHull Label :=
  closure_minimal (convexHull_min (fun _ h => h.1) (hull_convex _)) isClosed_closure

theorem enlarged_compact : IsCompact enlarged :=
  (matrixHull_compact _).of_isClosed_subset isClosed_closure enlarged_subset

theorem enlarged_bound {f : Data →L[ℝ] ℝ} {r : ℝ} (h : ∀ m ∈ marked, |f m| ≤ r)
    {m : Data} (hm : m ∈ enlarged) : |f m| ≤ r := by
  have hv : Convex ℝ {x : Data | |f x| ≤ r} := by
    intro x hx y hy a b ha hb hab
    change |f (a • x + b • y)| ≤ r
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans
      (by rw [← add_mul,hab,one_mul])
  exact closure_minimal (convexHull_min (fun _ hx => h _ hx) hv)
    (isClosed_le f.continuous.abs continuous_const) hm

end SynchronousBinary.Tsirelson.Band
