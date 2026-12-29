import SynchronousBinary.Tsirelson.GeneralSeriesCFC
import SynchronousBinary.Tsirelson.GlobalCriticalMovingBranch

/-! The physical stationarity equation with the Taylor coefficients
of an arbitrary analytic perturbation as Banach parameters. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.GlobalCritical.General
open Filter Topology Band Response.Phys
open scoped Matrix.Norms.Frobenius
variable {d n : ℕ} {L : Fin 4 → V (2*n+1) → Mat (2*n+1)}

abbrev Input := Edges × Coeff

def stationarity (L : Fin 4 → V d → Mat d) (r : ℝ) (p : Input × V d) : V d :=
  p.2 + grad (score p.1.1 L) p.2 + (2:ℝ) • project d (spectral r p.1.2 p.2)

lemma stationary_zero (L : Fin 4 → V d → Mat d) (r : ℝ) (x : V d) :
    stationarity L r (0,x) = x := by
  simp only [stationarity,Prod.fst_zero,Prod.snd_zero,spectral,eval_zero,
    grad_zero_score,map_zero,smul_zero,add_zero]

lemma stationary_analytic (h : Section n L) (r : ℝ) :
    AnalyticAt ℝ (stationarity L r) 0 := by
  let X := V (2*n+1)
  let p := ContinuousLinearMap.fst ℝ Input X
  have hx := (ContinuousLinearMap.snd ℝ Input X).analyticAt 0
  have hc := ((ContinuousLinearMap.fst ℝ Edges Coeff).comp p).analyticAt 0
  have ha := ((ContinuousLinearMap.snd ℝ Edges Coeff).comp p).analyticAt 0
  have hg : AnalyticAt ℝ (fun y : Input × X => grad (score y.1.1 L) y.2) 0 :=
    AnalyticAt.comp (g := fun q : Edges × X => grad (score q.1 L) q.2)
      (f := fun y : Input × X => (y.1.1,y.2)) (h.joint_grad 0) (hc.prod hx)
  have hs : AnalyticAt ℝ (fun y : Input × X => spectral r y.1.2 y.2) 0 :=
    AnalyticAt.comp (g := fun q : Coeff × X => spectral r q.1 q.2)
      (f := fun y : Input × X => (y.1.2,y.2)) (spectral_analytic _ _) (ha.prod hx)
  have hp := ((project (2*n+1)).toContinuousLinearMap.analyticAt _).comp hs
  exact (hx.add hg).add ((analyticAt_const (v := (2:ℝ))).smul hp)

theorem branch (h : Section n L) (r : ℝ) :
    ∃ a : Input → V (2*n+1), a 0 = 0 ∧ AnalyticAt ℝ a 0 ∧
      (∀ᶠ p in 𝓝 0, stationarity L r (p,a p) = 0) ∧
      (∀ᶠ q in 𝓝 0, stationarity L r q = 0 → q.2 = a q.1) :=
  implicit_at (stationarity L r) 0 (stationary_analytic h r) (stationary_zero L r)


lemma gradient_commutes (z : ℝ) (g : ℝ → ℝ) (x : V d) :
    let G := cfc g (SmoothTrace.anchor z x)
    G.transpose = G ∧ Commute G x.val := by
  have he : Commute (SmoothTrace.anchor z x) x.val := by
    simp only [Commute,SemiconjBy,SmoothTrace.anchor,mul_add,add_mul,mul_smul_comm,
      smul_mul_assoc,one_mul,mul_one]
  have ha : IsSelfAdjoint (cfc g (SmoothTrace.anchor z x)) := IsSelfAdjoint.cfc
  rw [←Matrix.isHermitian_iff_isSelfAdjoint,Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial] at ha
  exact ⟨ha,he.cfc_real g⟩

def level (n : ℕ) : ℝ := 2 + 2 / Rigid.size n

lemma stationary_commute (h : Section n L) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 (0 : V (2*n+1)), ∀ (D : Data) (a : Coeff),
      (∀ i j, D.c i j = D.c j i) → Models r (level n) a D.g →
      stationarity L r ((D.c,a),x) = 0 →
      ∀ i, Commute (D.physicalGrad (projection L x) i) (projection L x i) := by
  filter_upwards [h.commute_at_anchor,h.he,spectral_cfc (2*n+1) (level n) hr] with x hh he hc
  intro D a hs hg hstat i
  have ht := gradient_commutes (level n) D.g x
  have hx : ∑ j, projection L x j = SmoothTrace.anchor (level n) x := by
    rw [projection_sum he.2,SmoothTrace.anchor,bPhys,level]
    rw [show (4:ℝ)/Rigid.size n/2 = 2/Rigid.size n by ring]
  simp only [stationarity,hc a D.g hg] at hstat
  have h' := hh D.c hs _ ht.1 ht.2 hstat D.z D.b i
  rw [Data.physicalGrad]
  nth_rw 2 [hx]
  exact h'

lemma projections_analytic (h : Section n L) {a : Input → V (2*n+1)}
    (ha : AnalyticAt ℝ a 0) (h0 : a 0 = 0) (i : Fin 4) :
    AnalyticAt ℝ (fun p => projection L (a p) i) 0 := by
  have ha' := AnalyticAt.comp (f := a) (g := L i) (by rw [h0]; exact h.ha i) ha
  exact (analyticAt_const (v := (1/2:ℝ))).smul
    ((analyticAt_const (v := (1 : Mat (2*n+1)))).add ha')

theorem displacement_bound (h : Section n L) {a : Input → V (2*n+1)}
    (ha : AnalyticAt ℝ a 0) (h0 : a 0 = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in 𝓝 (0:Input), ∀ i,
      ‖projection L (a p) i - physical (sPhys n i)‖ ≤ K * ‖p‖ := by
  choose C s hs hc using fun i =>
    (projections_analytic h ha h0 i).hasStrictFDerivAt.exists_lipschitzOnWith
  let K := ∑ i, (C i : ℝ)
  have hC (i) : (C i : ℝ) ≤ K :=
    Finset.single_le_sum (fun i _ => (C i).coe_nonneg) (Finset.mem_univ _)
  refine ⟨K,(C 0).coe_nonneg.trans (hC 0),?_⟩
  filter_upwards [eventually_all.mpr hs] with p hp
  intro i
  have hle := ((hc i).dist_le_mul p (hp i) 0 (mem_of_mem_nhds (hs i))).trans
    (mul_le_mul_of_nonneg_right (hC i) dist_nonneg)
  rw [dist_zero_right,dist_eq_norm,h0] at hle
  simpa only [projection,h.h0,physical] using hle

end SynchronousBinary.Tsirelson.GlobalCritical.General
