import SynchronousBinary.Six.Analysis.SixResonantExpansion

/-! Propagation of the resonance gap to the determinant integral. The scale
is fixed using only the source gap and the arrays *before* the competing matrix
model is chosen. At this point the only missing implication to separation is the
six-projection clock comparison. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
noncomputable section
namespace SynchronousBinary.Six
open ClockIntegral MatrixAnalysis Filter Set Real
open scoped ComplexOrder CStarAlgebra MatrixOrder Matrix.Norms.L2Operator Topology
variable {I J : Type} [Fintype I] [Fintype J] {A : Type*} [CStarAlgebra A]

def clockScore (τ : A →ₗ[ℝ] ℝ) (F : Resolution I A) (E : Resolution J A)
    (a x l : I → ℝ) (b y r : J → ℝ) := clockD τ F E a x b y + (∑ i,l i*τ (F.proj i)) + ∑ j,r j*τ (E.proj j)

/-- The difficult direction of Proposition `clock`, using the convergent
trace-power series for the logarithm. -/
def ClockComparison : Prop := ∀ (I J : Type) [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (a x l : I → ℝ) (b y r : J → ℝ), (∀ i, 0<a i) → (∀ j, 0<b j) → ∀ (M : FiniteModel)
    (F : Resolution I M.algebra.toStarSubalgebra) (E : Resolution J M.algebra.toStarSubalgebra) (B : ℝ),
    B < clockScore (realPartTrace M.trace.toLinearMap) F E a x l b y r →
    ∃ (d : ℕ), 0<d ∧ ∃ (F' : Resolution I (CMatrix d)) (E' : Resolution J (CMatrix d)), B < clockScore (mTrace d) F' E' a x l b y r

private def q := π^2/48
private def k := π/12
private def scaled {I : Type*} (x : I → ℝ) (i : I) := k*x i
private def lc {I : Type*} (a l : I → ℝ) (s : ℝ) (i : I) := q*s^6*l i-π^2*s^3/24*a i
private def rc {I : Type*} (b r : I → ℝ) (s : ℝ) (i : I) := q*s^6*r i+π^2*s^3/24*b i

private theorem scaled_field (F : Resolution I A) (x : I → ℝ) : pvmField F (scaled x) = k • pvmField F x := by
  simp only [pvmField,scaled,Finset.smul_sum,mul_smul]

private theorem score_error [Nontrivial A] [PartialOrder A] [StarOrderedRing A] [Nonempty I] [Nonempty J]
    (τ : A →ₗ[ℝ] ℝ) (h1 : τ 1=1) (tr : ∀ a b, τ (a*b)=τ (b*a)) (starτ : ∀ a, τ (star a)=τ a)
    (ct : Continuous τ) (normτ : ∀ a,|τ a| ≤ ‖a‖) (F : Resolution I A) (E : Resolution J A)
    (a x l : I → ℝ) (b y r : J → ℝ) {s : ℝ} (s0 : 0≤s) (s1 : s≤1) (lSmall : s^3*lengthBound a b ≤ 1)
    (pSmall : s^6*lengthBound (scaled x) (scaled y) ≤ 1) :
    |clockScore τ F E (fun i => 1+s^3*a i) (fun i => s^6*scaled x i) (lc a l s)
      (fun j => 1-s^3*b j) (fun j => s^6*scaled y j) (rc b r s) -
        (-π^2/12+q*s^6*absoluteScore τ F E a x l b y r)| ≤ errorConstant (lengthBound a b) (lengthBound (scaled x) (scaled y))*s^7 := by
  have H := resonance_expansion τ h1 tr starτ ct normτ F E a (scaled x) b (scaled y) s0 s1 lSmall pSmall
  dsimp only at H
  rw [scaled_field,scaled_field,← smul_add,CFC.abs_smul,Real.norm_eq_abs,abs_of_nonneg (by dsimp [k]; positivity : 0≤k),map_smul,smul_eq_mul] at H
  have μ (v : I → ℝ) : τ (pvmField F v)=∑ i,v i*τ (F.proj i) := by simp only [pvmField,map_sum,map_smul,smul_eq_mul]
  have ν (v : J → ℝ) : τ (pvmField E v)=∑ i,v i*τ (E.proj i) := by simp only [pvmField,map_sum,map_smul,smul_eq_mul]
  rw [map_sub,μ,ν] at H
  apply le_of_eq_of_le _ H
  congr 1
  simp only [clockScore,absoluteScore,lc,rc,sub_mul,add_mul,mul_assoc,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  dsimp only [q,k]; ring

private lemma nonempty_outcomes {A : Type*} [Ring A] [StarRing A] [Nontrivial A] (F : Resolution I A) : Nonempty I := by
  by_contra! emp
  exact zero_ne_one (by simpa using F.total : (0:A)=1)

/-- The resonance expansion implies the actual score comparison, with no
external analytic hypothesis. -/
theorem ClockComparison.absolute (clock : ClockComparison) : AbsoluteComparison := by
  intro I J _ _ a x l b y r M F E B hB
  let τ := realPartTrace M.trace.toLinearMap
  let : Nontrivial M.algebra.toStarSubalgebra := nontrivial_of_ne 0 1 (fun he => by
    have eq := congrArg M.trace he; simp [M.normalized] at eq)
  let : Nonempty I := nonempty_outcomes F; let : Nonempty J := nonempty_outcomes E
  let L := lengthBound a b; let V := lengthBound (scaled x) (scaled y)
  let C := errorConstant L V
  let target := absoluteScore τ F E a x l b y r
  let mid := (B+target)/2
  change B<target at hB
  have qpos : 0<q := by unfold q; positivity
  have gap : 0<q*((target-B)/2) := mul_pos qpos (by linarith)
  have ev (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ) (lt : f 0<c) : ∀ᶠ s in 𝓝[>] (0:ℝ), f s < c :=
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds lt)
  have pick : ∀ᶠ s in 𝓝[>] (0:ℝ), 0<s ∧ s<1 ∧ s^3*L<1 ∧ s^6*V<1 ∧ s*C<q*((target-B)/2) := by
    filter_upwards [self_mem_nhdsWithin (a:= (0:ℝ)) (s:=Ioi 0),ev id continuous_id 1 (by norm_num),
      ev (fun s => s^3*L) (by fun_prop) 1 (by norm_num),ev (fun s => s^6*V) (by fun_prop) 1 (by norm_num),
      ev (fun s => s*C) (by fun_prop) _ (by simpa using gap)] with s sp s1 hs ht hg
    exact ⟨sp,s1,hs,ht,hg⟩
  obtain ⟨s,sp,s1,hs,ht,hg⟩ := pick.exists
  have sep : C*s^7 < (q*s^6)*((target-B)/2) := by simpa only [show s^7=s^6*s by ring,mul_assoc,mul_left_comm,mul_comm] using mul_lt_mul_of_pos_left hg (pow_pos sp 6)
  let K := -π^2/12+q*s^6*mid
  have ll (i) : 0<1+s^3*a i := by
    have hi := (abs_le.mp ((le_arrayBound a i).trans (le_add_of_nonneg_right (arrayBound_nonneg b)))).1
    change -L ≤ a i at hi
    nlinarith only [hs,mul_le_mul_of_nonneg_left hi (pow_nonneg sp.le 3)]
  have rr (j) : 0<1-s^3*b j := by
    have hj := (le_abs_self _).trans ((le_arrayBound b j).trans (le_add_of_nonneg_left (arrayBound_nonneg a)))
    change b j ≤ L at hj
    nlinarith only [hs,mul_le_mul_of_nonneg_left hj (pow_nonneg sp.le 3)]
  have source := score_error τ (congrArg Complex.re M.normalized) (fun u v => congrArg Complex.re (M.cyclic u v))
    (fun u => by change (M.trace (star u)).re = _; rw [map_star]; rfl) (Complex.continuous_re.comp (map_continuous M.trace))
    (normalized_trace_contracts M) F E a x l b y r sp.le s1.le hs.le ht.le
  have win : K < clockScore τ F E (fun i => 1+s^3*a i) (fun i => s^6*scaled x i) (lc a l s)
      (fun j => 1-s^3*b j) (fun j => s^6*scaled y j) (rc b r s) := by
    have lower := (abs_le.mp source).1
    change -(C*s^7) ≤ _ - (-π^2/12+q*s^6*target) at lower
    dsimp only [K,mid]; linarith only [lower,sep]
  obtain ⟨d,hd,F',E',compare⟩ := clock I J _ _ _ _ _ _ ll rr M F E K win
  let : NeZero d := ⟨hd.ne'⟩
  have comp := score_error (mTrace d) (mTrace_one hd) (matrixTraceReal_mul_comm d)
    (fun u => by simp only [mTrace_norm,normalizedTrace_star,Complex.star_def,Complex.conj_re]) (matrixTraceRealCLM d).continuous
    (fun u => by rw [mTrace_norm]; exact (Complex.abs_re_le_norm _).trans (norm_normalizedTrace_le_matrixOpNorm u))
    F' E' a x l b y r sp.le s1.le hs.le ht.le
  refine ⟨d,hd,F',E', (mul_lt_mul_iff_right₀ (mul_pos qpos (pow_pos sp 6))).mp ?_⟩
  dsimp only [K,mid] at compare
  have upper := (abs_le.mp comp).2
  change _ - _ ≤ C*s^7 at upper
  linarith only [compare,upper,sep]

/-- The determinant-integral score from `clock.tex` has a strict gap between
some finite tracial PVM pair and all matrix PVM pairs, for fixed positive
lengths, phases and marginal coefficients. -/
theorem not_clockComparison : ¬ ClockComparison := fun h => not_absoluteComparison h.absolute

/-- One fixed list of positive lengths, phases and marginals separates a tracial
clock score from every finite matrix score, with one and the same threshold. -/
theorem exists_clock_gap : ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
    (a x l : I → ℝ) (b y r : J → ℝ), (∀ i, 0<a i) ∧ (∀ j, 0<b j) ∧
    ∃ (M : FiniteModel) (F : Resolution I M.algebra.toStarSubalgebra) (E : Resolution J M.algebra.toStarSubalgebra) (B : ℝ),
    B < clockScore (realPartTrace M.trace.toLinearMap) F E a x l b y r ∧
    ∀ d : ℕ, 0<d → ∀ (F' : Resolution I (CMatrix d)) (E' : Resolution J (CMatrix d)), clockScore (mTrace d) F' E' a x l b y r ≤ B := by
  classical
  have h := not_clockComparison
  unfold ClockComparison at h
  push Not at h
  obtain ⟨I,J,fi,fj,ni,nj,rest⟩ := h
  exact ⟨I,J,fi,fj,ni,nj,rest⟩

theorem six_strict_of_clock_transfer (transfer : qa (Fin 6)=qc (Fin 6) → ClockComparison) : qa (Fin 6) ⊂ qc (Fin 6) :=
  six_strict_of_absolute_transfer (fun eq => (transfer eq).absolute)

end SynchronousBinary.Six
