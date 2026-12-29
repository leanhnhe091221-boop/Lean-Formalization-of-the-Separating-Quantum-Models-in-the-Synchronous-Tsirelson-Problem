import SynchronousBinary.Tsirelson.FlowSectionVaryingEndpoints

/-! An analytic section on the product with variable weights. The
first jet has precisely the same formula as for a fixed frame. -/

noncomputable section
namespace SynchronousBinary.Tsirelson.Response.Flow.Varying
open Filter Topology
open scoped ENNReal
set_option maxHeartbeats 1300000
variable {ι : Type*} {A : ι → Type*}
  [∀ j, NormedRing (A j)] [∀ j, NormedAlgebra ℝ (A j)] [∀ j, StarRing (A j)]
  [∀ j, NormOneClass (A j)]
  [∀ j, NormedStarGroup (A j)] [∀ j, StarModule ℝ (A j)] [∀ j, CompleteSpace (A j)]
  (F : Varying A)
local notation "Z∞" => lp A ∞


omit [∀ j, StarModule ℝ (A j)] [∀ j, NormedStarGroup (A j)] in
theorem section_derivative (i : Fin 4) (U Y : Z∞ → Z∞)
    (hu : U 0 = 1) (hy : Y 0 = 0) (ha : AnalyticAt ℝ U 0) (hb : AnalyticAt ℝ Y 0)
    (hl : AnalyticAt ℝ (fun x => U x * F.block (Y x) i * Ring.inverse (U x)) 0)
    {x a : Z∞} (du : fderiv ℝ U 0 x = a) (dy : fderiv ℝ Y 0 x = x) :
    fderiv ℝ (fun x => U x * F.block (Y x) i * Ring.inverse (U x)) 0 x =
      bracket (F.T i x + a) (F.s i) := by
  have hx : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).smul_const x
  have hu' := ha.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hx (by simp)
  have hy' := hb.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hx (by simp)
  rw [du] at hu'
  rw [dy] at hy'
  have hi : HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ Z∞ 1 1)) (1:Z∞) :=
    hasFDerivAt_ringInverse (1:Z∞ˣ)
  have hd := hi.comp_hasDerivAt_of_eq _ hu' (by simp [hu])
  have ht := (F.T i).hasFDerivAt.comp_hasDerivAt _ hy'
  have hr := deriv_rotate ht (by simp [hy]) (F.s i)
  have e := hl.hasStrictFDerivAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hx (by simp)
  rw [e.unique ((hu'.mul hr).mul hd)]
  simp [hu,hy,bracket,ContinuousLinearMap.mulLeftRight_apply]
  noncomm_ring

/-- The exact local section and formula (7.2) for its first derivative. -/
theorem section_exists :
    ∃ L : Fin 4 → Z∞ → Z∞, (∀ i, L i 0 = F.s i) ∧ (∀ i, AnalyticAt ℝ (L i) 0) ∧
      (∀ i x, F.E x = 0 →
        fderiv ℝ (L i) 0 x = bracket (F.T i x + (1/2:ℝ) • F.C 0 x) (F.s i)) ∧
      (∀ᶠ x in 𝓝 (0:Z∞), F.E x = 0 → star x = x →
        (∀ i, star (L i x) = L i x ∧ L i x * L i x = 1) ∧
        ∀ j, ∑ i, (F.F j).w i • L i x j = (F.F j).b • (1:A j) + x j) := by
  obtain ⟨U,Y,hu,hy,ha,hb,du,dy,he⟩ := F.gauge_endpoints
  let L := fun i x => U x * F.block (Y x) i * Ring.inverse (U x)
  have hl (i : Fin 4) : AnalyticAt ℝ (L i) 0 := by
    have hi : AnalyticAt ℝ Ring.inverse (U 0) := by
      rw [hu]
      exact analyticAt_inverse (1:Z∞ˣ)
    have hs : AnalyticAt ℝ (fun x => F.block x i) (Y 0) := by
      rw [hy]
      exact F.analytic_block i
    exact (ha.mul (hs.comp hb)).mul (hi.comp ha)
  refine ⟨L,by intro i; simp [L,hu,hy,block],hl,
    fun i x hx => F.section_derivative i U Y hu hy ha hb (hl i) (du x hx) (dy x),?_⟩
  filter_upwards [he] with x h
  intro hx hs
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h hx hs
  have hL (i : Fin 4) (j : ι) :
      L i x j = U x j * (F.F j).block (Y x j) i * star (U x j) := by
    unfold L
    rw [Frame.unit_inverse h₁ h₂]
    change U x j * F.block (Y x) i j * star (U x j) = _
    rw [F.block_ev h₄]
  have hU (j : ι) : U x j * star (U x j) = 1 := congrArg (fun z : Z∞ => z j) h₂
  constructor
  · intro i
    have hj (j : ι) : star (L i x j) = L i x j ∧ L i x j * L i x j = 1 := by
      obtain ⟨hi,hi'⟩ := (F.F j).block_symmetry (congrArg (fun z : Z∞ => z j) h₃)
        (F.good_ev h₄ j) i
      have h' : star (U x j) * U x j = 1 := congrArg (fun z : Z∞ => z j) h₁
      rw [hL]
      constructor
      · simp [star_mul,hi,mul_assoc]
      · simp only [mul_assoc,show ∀ a : A j, star (U x j) * (U x j * a) = a from
          fun a => by rw [←mul_assoc,h',one_mul]]
        rw [←mul_assoc ((F.F j).block (Y x j) i),hi',one_mul,hU]
    exact ⟨lp.ext (funext fun j => (hj j).1),lp.ext (funext fun j => (hj j).2)⟩
  · intro j
    have e : U x j * F.mu (Y x) j * star (U x j) = x j := congrArg (fun z : Z∞ => z j) h₅
    rw [F.mu_ev h₄] at e
    simp only [hL,(F.F j).weighted_conjugation _ _ (hU j),e]

end SynchronousBinary.Tsirelson.Response.Flow.Varying
