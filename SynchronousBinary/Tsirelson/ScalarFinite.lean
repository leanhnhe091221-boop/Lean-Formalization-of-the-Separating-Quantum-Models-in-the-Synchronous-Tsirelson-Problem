import SynchronousBinary.Tsirelson.ScalarCentral
/-! ## The minimizing face in a general finite tracial von Neumann algebra -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.ScalarTrace
open scoped ComplexOrder CStarAlgebra
open VonNeumannOrder VonNeumannFactor HilbertMatrix MatrixSpectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem finite_column (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (one : τ 1 = 1)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (faith : ∀ a, τ (star a * a) = 0 → a = 0)
    (P : Matrix J J M.toStarSubalgebra) (p : IsStarProjection P)
    (κ : ℝ) (hk : κ < 1) (partialTrace : (∑ j, P j j) = κ • (1 : M.toStarSubalgebra)) (j : J) :
    ∃ V : J → M.toStarSubalgebra, blocks V = P ∧ IsStarProjection (∑ i, Y V i) ∧
      (∑ i, X V i) = κ • (1 : M.toStarSubalgebra) := by
  let Φ := amplificationEquiv (I := J) M
  let ρ := representedTrace Φ τ
  let E : Matrix J J M.toStarSubalgebra := Matrix.single j j 1
  have e : IsStarProjection E := by
    constructor
    · change E * E = E
      simp [E, Matrix.single_mul_single_same]
    · change E.conjTranspose = E
      simp [E]
  have order : ∀ Z, IsStarProjection Z → (∀ A, Commute Z A) →
      ρ (Z * Φ P) ≤ ρ (Z * Φ E) := by
    intro Z proj central
    have hz : Φ.symm Z ∈ Set.center (Matrix J J M.toStarSubalgebra) := by
      rw [Semigroup.mem_center_iff]
      intro a
      simpa only [map_mul,Φ.symm_apply_apply] using congrArg Φ.symm (central (Φ a)).symm.eq
    rw [Matrix.center_eq_scalar_image] at hz
    obtain ⟨x,_,eq⟩ := hz
    have ht (B : Matrix J J M.toStarSubalgebra) : ρ (Z * Φ B) = τ (x * ∑ i, B i i) := by
      simp only [ρ,representedTrace_apply,map_mul,Φ.symm_apply_apply,← eq,Matrix.scalar_apply,
        Matrix.diagonal_mul,Finset.mul_sum,map_sum]
    have he : ρ (Z * Φ E) = τ x := by
      rw [ht]
      simp [E,Matrix.single]
    have pos : 0 ≤ τ x := by
      rw [← he]
      apply ρ.map_nonneg
      have h : IsStarProjection (Φ E) := e.map Φ
      have b := star_mul_self_nonneg (Z * Φ E)
      rwa [star_mul,h.isSelfAdjoint.star_eq,proj.isSelfAdjoint.star_eq,
        mul_assoc,← mul_assoc Z,proj.isIdempotentElem.eq,← mul_assoc,← (central _).eq,
        mul_assoc,h.isIdempotentElem.eq] at b
    rw [he,ht,partialTrace,mul_smul_comm,mul_one,← Complex.coe_smul,map_smul,smul_eq_mul]
    exact mul_le_of_le_one_left pos (Complex.le_def.mpr ⟨hk.le,rfl⟩)
  obtain ⟨v,vi,vf,vt⟩ := compare_central _ ρ (representedTrace_properties Φ τ one cyc).2
    (AmplifiedTrace.faithful M τ faith) (Φ E) (Φ P) (e.map Φ) (p.map Φ) order
  have eq : star (Φ.symm v) * Φ.symm v = P := by
    simpa only [map_mul,map_star,Φ.symm_apply_apply] using congrArg Φ.symm vi
  have row : E * Φ.symm v = Φ.symm v := by
    simpa only [map_mul,Φ.symm_apply_apply] using congrArg Φ.symm vf
  have tp : Φ.symm v * P = Φ.symm v := by
    simpa only [map_mul,Φ.symm_apply_apply] using congrArg Φ.symm vt
  obtain ⟨V,hV,proj⟩ := column_of_row P (Φ.symm v) j eq row tp
  refine ⟨V,hV,proj,?_⟩
  change (∑ i, blocks V i i) = _
  rw [hV,partialTrace]

theorem finite_column_bound {I : Type*} [Fintype I] [DecidableEq I]
    (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (one : τ 1 = 1)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (faith : ∀ a, τ (star a * a) = 0 → a = 0)
    (V : Option I → M.toStarSubalgebra) (B : M.toStarSubalgebra)
    (hB : IsStarProjection B) (c : I → ℝ) (hc : ∀ i, 0 < c i)
    (D η r : ℝ) (hD : 0 < D) [Fintype (Lower c D)]
    (hr : r * (Fintype.card (Lower c D) + η) = 1) (rp : 0 < r)
    (sX : (∑ i, X V i) = (1-r) • (1 : M.toStarSubalgebra))
    (sY : (∑ i, Y V i) = B) :
    let target := r^2 * ((∑ u : Lower c D, cost c u.val) + η * D)
    target ≤ (∑ i, c i * (τ (X V (some i))).re) ∧
    ((∑ i, c i * (τ (X V (some i))).re) = target →
      ∃ L : M.toStarSubalgebra, IsSelfAdjoint L ∧
      Commute (Matrix.diagonal (fun i => withRoot 0 c i • (1 : M.toStarSubalgebra) + L))
        (blocks V)) := by
  intro target
  let ρ := Complex.reCLM.toLinearMap.comp (τ.toLinearMap.restrictScalars ℝ)
  have unit : ρ 1 = 1 := by change (τ 1).re = 1; rw [one, Complex.one_re]
  have cyclic : ∀ a b, ρ (a*b) = ρ (b*a) := fun a b => congrArg Complex.re (cyc a b)
  have pos : ∀ a, 0 ≤ ρ (star a * a) :=
    fun a => (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg a))).1
  have faithful : ∀ a, ρ (star a * a) = 0 → a = 0 :=
    fun a h => faith a (Complex.ext h
      (Complex.nonneg_iff.mp (τ.map_nonneg (star_mul_self_nonneg a))).2.symm)
  obtain ⟨U, _, u, ho⟩ := polar_finite M τ cyc faith (V none)
  let W := fun i => rotate V U (some i)
  let o := rotate V U none
  let E := 1 - star U * B * U
  obtain ⟨proj, sum⟩ := rotate_initial V U B u hB sY
  have same : ∀ i, X (rotate V U) i = X V i := fun i => rotate_pair V U u i i
  have tx : o * star o + (∑ i, X W i) = (1-r) • (1 : M.toStarSubalgebra) := by
    change X (rotate V U) none + (∑ i, X (rotate V U) (some i)) = _
    rw [← Fintype.sum_option]
    simp only [same, sX]
  have ty : star o * o + (∑ i, Y W i) = 1 - E := by
    change Y (rotate V U) none + (∑ i, Y (rotate V U) (some i)) = _
    rw [← Fintype.sum_option, sum, show 1 - E = star U * B * U from sub_sub_cancel _ _]
  have rot : withRoot o W = rotate V U := by funext i; cases i <;> rfl
  have blockeq : blocks (withRoot o W) = blocks V := by
    rw [rot]
    apply Matrix.ext
    intro i j
    exact rotate_pair V U u i j
  have eq : ∀ i, X W i = X V (some i) := fun i => same _
  have conclusion := column_bound ρ unit cyclic pos faithful (vonNeumann_supports M τ cyc)
    W o E ho proj.one_sub c hc D η r hD hr rp tx ty
  simp only [eq, blockeq] at conclusion
  exact conclusion


theorem finite_projection_bound {I : Type*} [Fintype I] [DecidableEq I]
    (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (one : τ 1 = 1)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (faith : ∀ a, τ (star a * a) = 0 → a = 0)
    (c : I → ℝ) (hc : ∀ i, 0 < c i) (D η r : ℝ) (hD : 0 < D)
    [Fintype (Lower c D)] (hr : r * (Fintype.card (Lower c D) + η) = 1) (rp : 0 < r)
    (P : Matrix (Option I) (Option I) M.toStarSubalgebra) (p : IsStarProjection P)
    (partialTrace : (∑ j, P j j) = (1-r) • (1 : M.toStarSubalgebra)) :
    let target := r^2 * ((∑ u : Lower c D, cost c u.val) + η * D)
    target ≤ (∑ i, c i * (τ (P (some i) (some i))).re) ∧
    ((∑ i, c i * (τ (P (some i) (some i))).re) = target →
      ∃ L : M.toStarSubalgebra, IsSelfAdjoint L ∧
      Commute (Matrix.diagonal (fun i => withRoot 0 c i • (1 : M.toStarSubalgebra) + L)) P) := by
  obtain ⟨V, hV, proj, sx⟩ := finite_column M τ one cyc faith P p (1-r) (by linarith)
    partialTrace none
  rw [← hV]
  exact finite_column_bound M τ one cyc faith V _ proj c hc D η r hD hr rp sx rfl


variable {I : Type*} [Fintype I] [DecidableEq I]

theorem extract_finite_projection
    (M : VonNeumannAlgebra H)
    (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (one : τ 1 = 1)
    (cyc : ∀ a b, τ (a*b) = τ (b*a)) (faith : ∀ a, τ (star a * a) = 0 → a = 0)
    (c : I → ℝ) (hc : ∀ i, 0 < c i) (D η r : ℝ) (hD : 0 < D) (hη : 0 < η)
    [Fintype (Lower c D)] [Fintype (TopWord c D)]
    (hr : r * (Fintype.card (Lower c D) + η) = 1) (rp : 0 < r)
    (P : Matrix (Option I) (Option I) M.toStarSubalgebra) (p : IsStarProjection P)
    (partialTrace : (∑ j, P j j) = (1-r) • (1 : M.toStarSubalgebra))
    (eqn : (∑ i, c i * (τ (P (some i) (some i))).re) =
      r^2 * ((∑ u : Lower c D, cost c u.val) + η * D)) :
    ∃ F : Frame c D η M.toStarSubalgebra, F.p = 1 ∧ (τ F.e).re = r ∧ F.P r = P := by
  obtain ⟨V,hV,proj,sx⟩ := finite_column M τ one cyc faith P p (1-r)
    (by linarith) partialTrace none
  rw [← hV] at eqn ⊢
  exact extract_from_column M τ one cyc faith V _ proj c hc D η r hD hη hr rp sx rfl eqn
    (polar_finite M τ cyc faith (V none))

end SynchronousBinary.Tsirelson.ScalarTrace

