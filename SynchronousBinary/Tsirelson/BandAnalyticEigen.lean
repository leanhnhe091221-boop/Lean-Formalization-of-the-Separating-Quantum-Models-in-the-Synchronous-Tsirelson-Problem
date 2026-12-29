import SynchronousBinary.Tsirelson.ResponseAnalytic
import SynchronousBinary.Tsirelson.BandSpectral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! §12.2. A prescribed orthonormal eigenbasis at a simple real spectrum
extends analytically with the corresponding eigenvalues. The two equations
used for each branch are normalization and the full eigenvector equation. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Band
open Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {A : E → Mat d}

namespace SpectralBranch
abbrev Pair (d : ℕ) := ℝ × (Fin d → ℝ)

def equation (A : E → Mat d) (x : E) (e : ℝ) (v : Fin d → ℝ) (z : E × Pair d) : Pair d :=
  ((∑ k, (v k + z.2.2 k)^2) - 1,
    fun j => (∑ k, A (x + z.1) j k * (v k + z.2.2 k)) -
      (e + z.2.1) * (v j + z.2.2 j))

def first (M : Mat d) (e : ℝ) (v : Fin d → ℝ) (p : Pair d) : Pair d :=
  (2 * ∑ k, v k * p.2 k,
    fun j => (∑ k, M j k * p.2 k) - e * p.2 j - p.1 * v j)

def second (p : Pair d) : Pair d :=
  (∑ k, p.2 k^2, fun j => -(p.1 * p.2 j))

theorem analytic (ha : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x)
    (e : ℝ) (v : Fin d → ℝ) : AnalyticAt ℝ (equation A x e v) 0 := by
  have ht : AnalyticAt ℝ (fun z : E × Pair d => z.2.2) 0 :=
    analyticAt_snd.comp analyticAt_snd
  have hv (j : Fin d) : AnalyticAt ℝ (fun z : E × Pair d => v j + z.2.2 j) 0 :=
    analyticAt_const.add
      (((ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).analyticAt _).comp ht)
  have he : AnalyticAt ℝ (fun z : E × Pair d => e + z.2.1) 0 :=
    analyticAt_const.add (analyticAt_fst.comp analyticAt_snd)
  have hm (j k) : AnalyticAt ℝ (fun z : E × Pair d => A (x + z.1) j k) 0 :=
    AnalyticAt.comp (g := fun y => A y j k) (f := fun z : E × Pair d => x + z.1)
      (by simpa using ha j k) (analyticAt_const.add analyticAt_fst)
  unfold equation
  apply AnalyticAt.prod
  · apply AnalyticAt.sub _ analyticAt_const
    apply Finset.analyticAt_fun_sum
    exact fun k _ => (hv k).pow 2
  · apply AnalyticAt.pi
    intro j
    apply AnalyticAt.sub _ (he.mul (hv j))
    apply Finset.analyticAt_fun_sum
    exact fun k _ => (hm j k).mul (hv k)


omit [NormedSpace ℝ E] in
theorem vertical {e : ℝ} {v : Fin d → ℝ} (hn : ∑ k, v k ^ 2 = 1)
    (he : Eig (A x) e v) (p : Pair d) (t : ℝ) :
    equation A x e v (0,t • p) = t • first (A x) e v p + (t*t) • second p := by
  apply Prod.ext
  · change (∑ k, (v k + t*p.2 k)^2) - 1 = t * (2 * ∑ k, v k*p.2 k) +
      t*t*(∑ k, p.2 k^2)
    rw [← hn,← Finset.sum_sub_distrib]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · funext j
    change (∑ k, A (x+0) j k * (v k + t*p.2 k)) - (e+t*p.1)*(v j+t*p.2 j) =
      t * ((∑ k, A x j k * p.2 k) - e*p.2 j - p.1*v j) + t*t*(-(p.1*p.2 j))
    simp only [add_zero, mul_add, Finset.sum_add_distrib,he j]
    have h : (∑ k, A x j k * (t*p.2 k)) = t * ∑ k, A x j k * p.2 k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h]
    ring

theorem derivative (ha : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x)
    {e : ℝ} {v : Fin d → ℝ} (hn : ∑ k, v k ^ 2 = 1)
    (he : Eig (A x) e v) (p : Pair d) :
    fderiv ℝ (equation A x e v) 0 (0,p) = first (A x) e v p := by
  have h₀ := hasDerivAt_id' (0:ℝ)
  have hv : HasDerivAt (fun t : ℝ => t • p) p 0 := by simpa using! h₀.smul_const p
  have hpath := (hasDerivAt_const (0:ℝ) (0:E)).prodMk hv
  have h := (analytic ha e v).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath
    (by simp; rfl)
  simp only [Function.comp_def,vertical hn he] at h
  apply h.unique
  simpa using! (h₀.smul_const (first (A x) e v p)).fun_add
    ((h₀.fun_mul h₀).smul_const (second p))


theorem first_eq_zero {M : Mat d} (hx : M.IsSymm) {w : Family d} {r : Fin d → ℝ}
    (hi : Function.Injective r) (ho : OrthoRows w) (he : ∀ i, Eig M (r i) (w i))
    (i : Fin d) (p : Pair d) (h : first M (r i) (w i) p = 0) : p = 0 := by
  have h₀ : 2 * ∑ j, w i j * p.2 j = 0 := congrArg Prod.fst h
  have h₁ (j) : ∑ k, M j k * p.2 k = r i * p.2 j + p.1 * w i j := by
    have h' : (∑ k, M j k * p.2 k) - r i * p.2 j - p.1 * w i j = 0 :=
      congrFun (congrArg Prod.snd h) j
    exact (sub_eq_iff_eq_add'.mp (sub_eq_zero.mp h'))
  have hm (l) : (r l - r i) * (∑ k, w l k * p.2 k) =
      p.1 * (if l = i then 1 else 0) := by
    rw [sub_mul, ← (he l).swap hx,← ho l i,sub_eq_iff_eq_add']
    simp only [h₁,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h₂ : p.1 = 0 := by simpa using (hm i).symm
  have h₃ (l) : ∑ k, w l k * p.2 k = 0 := by
    by_cases hli : l = i
    · subst l
      exact (mul_eq_zero.mp h₀).resolve_left (by norm_num)
    have h' := hm l
    rw [if_neg hli,mul_zero] at h'
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr (hi.ne hli))
  refine Prod.ext h₂ (funext fun k => ?_)
  exact (ho.expand p.2 k).symm.trans (by simp [h₃])


variable [CompleteSpace E]

theorem branch (ha : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x)
    (hx : (A x).IsSymm) {w : Family d} {r : Fin d → ℝ}
    (hi : Function.Injective r) (ho : OrthoRows w) (he : ∀ i, Eig (A x) (r i) (w i))
    (i : Fin d) :
    ∃ (e : E → ℝ) (v : E → Fin d → ℝ), e x = r i ∧ v x = w i ∧
      AnalyticAt ℝ e x ∧ AnalyticAt ℝ v x ∧ ∀ᶠ y in 𝓝 x,
        (∑ j, v y j ^ 2) = 1 ∧ Eig (A y) (e y) (v y) := by
  let G := equation A x (r i) (w i)
  let H := (fderiv ℝ G 0).comp (ContinuousLinearMap.inr ℝ E (Pair d))
  have hinj : Function.Injective H.toLinearMap := by
    intro p q hp
    apply sub_eq_zero.mp
    have hz : H (p-q) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hp
    exact first_eq_zero hx hi ho he i (p-q)
      ((derivative ha (ho.unit i) (he i) _).symm.trans hz)
  let B := (LinearEquiv.ofBijective H.toLinearMap
    ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have h₀ : G 0 = 0 := by
    simpa using! vertical (ho.unit i) (he i) 0 0
  obtain ⟨g,hg,hga,_,hge,_⟩ :=
    Response.implicit_zero G B (analytic ha _ _) h₀ (fun _ => rfl)
  have hy : AnalyticAt ℝ (fun y => y - x) x := analyticAt_id.sub analyticAt_const
  have hh : AnalyticAt ℝ (fun y => g (y-x)) x :=
    AnalyticAt.comp (g := g) (by simpa using hga) hy
  refine ⟨fun y => r i + (g (y-x)).1,fun y => w i + (g (y-x)).2,by simp [hg],
    by simp [hg],analyticAt_const.add (analyticAt_fst.comp hh),
    analyticAt_const.add (analyticAt_snd.comp hh),?_⟩
  have ht : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by simpa using hy.continuousAt.tendsto
  filter_upwards [ht.eventually hge] with y hy'
  constructor
  · exact sub_eq_zero.mp (congrArg Prod.fst hy')
  · intro j
    have hj := congrFun (congrArg Prod.snd hy') j
    simp only [G,equation,add_comm x,sub_add_cancel,Prod.snd_zero,Pi.zero_apply] at hj
    exact sub_eq_zero.mp hj

end SpectralBranch

theorem analytic_eigenbasis_of_entries [CompleteSpace E]
    (ha : ∀ i j, AnalyticAt ℝ (fun y => A y i j) x) (hx : (A x).IsSymm)
    (w : Family d) (r : Fin d → ℝ) (hi : Function.Injective r) (ho : OrthoRows w)
    (he : ∀ i, Eig (A x) (r i) (w i)) :
    ∃ e : E → Fin d → ℝ, ∃ v : E → Family d, e x = r ∧ v x = w ∧
      AnalyticAt ℝ e x ∧ AnalyticAt ℝ v x ∧
      ∀ᶠ y in 𝓝 x, (A y).IsSymm → Function.Injective (e y) ∧ OrthoRows (v y) ∧
        ∀ i, Eig (A y) (e y i) (v y i) := by
  choose e v he₀ hv₀ hae hav hb using SpectralBranch.branch ha hx hi ho he
  refine ⟨fun y i => e i y,fun y i => v i y,funext he₀,funext hv₀,
    AnalyticAt.pi hae,AnalyticAt.pi hav,?_⟩
  have hn : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → e i y ≠ e j y := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    have h : e i x - e j x ≠ 0 := by rw [he₀,he₀]; exact sub_ne_zero.mpr (hi.ne hij)
    filter_upwards [((hae i).continuousAt.sub (hae j).continuousAt).eventually_ne h]
      with y hy _
    exact sub_ne_zero.mp hy
  filter_upwards [hn,eventually_all.mpr hb] with y hin hys hs
  refine ⟨fun i j h => by_contra fun hn => hin i j hn h,?_,fun i => (hys i).2⟩
  intro i j
  by_cases hij : i=j
  · subst j
    simpa only [if_true,sq] using (hys i).1
  rw [if_neg hij]
  have h := (hys i).2.swap hs (v j y)
  simp only [(hys j).2 _,mul_left_comm (v i y _) (e j y),← Finset.mul_sum] at h
  exact (mul_eq_zero.mp (show (e i y - e j y) * (∑ k, v i y k * v j y k) = 0 by
    rw [sub_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr <| hin i j hij)

theorem analytic_eigenbasis (X : Mat d) (hx : X.IsSymm) (w : Family d)
    (r : Fin d → ℝ) (hi : Function.Injective r) (ho : OrthoRows w)
    (he : ∀ i, Eig X (r i) (w i)) :
    ∃ e : Mat d → Fin d → ℝ, ∃ v : Mat d → Family d, e X = r ∧ v X = w ∧
      AnalyticAt ℝ e X ∧ AnalyticAt ℝ v X ∧
      ∀ᶠ Y in 𝓝 X, Y.IsSymm → Function.Injective (e Y) ∧ OrthoRows (v Y) ∧
        ∀ i, Eig Y (e Y i) (v Y i) := by
  refine analytic_eigenbasis_of_entries (A := id) (x := X) ?_ hx w r hi ho he
  intro i j
  let f : Mat d →ₗ[ℝ] ℝ :=
    { toFun := fun Y => Y i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact f.toContinuousLinearMap.analyticAt _

end SynchronousBinary.Tsirelson.Band
