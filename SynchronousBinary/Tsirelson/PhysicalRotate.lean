import SynchronousBinary.Tsirelson.PhysicalReal
import SynchronousBinary.Tsirelson.ContrastPhysical

/-! The velocity (7.2) in orthogonally rotated physical coordinates,
including its compatibility with the real form. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace SynchronousBinary.Tsirelson.Physical
open Matrix
open Band (sPhys bPhys)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bar : Mat ι →+* Mat ι := (starRingEnd ℂ).mapMatrix

lemma bar_apply (X : Mat ι) (i j : ι) : bar X i j = star (X i j) := rfl

lemma bar_smul (r : ℝ) (X : Mat ι) : bar (r • X) = r • bar X := by
  ext i j
  simp [bar_apply]

lemma bar_D (s : Mat ι) (hs : bar s = s) (X : Mat ι) :
    bar (D s X) = D s (bar X) := by
  rw [D_apply,map_sub,map_mul,map_mul,hs,D_apply]

lemma bar_E (X : Mat ι) : bar (E X) = E (bar X) := by
  have h : trace (bar X) = star (trace X) := by
    simp [trace,bar_apply,star_sum]
  rw [E_apply,E_apply,h]
  ext i j
  simp only [bar_apply,Matrix.smul_apply,smul_eq_mul,star_mul,star_div₀,star_natCast]
  by_cases e : i = j <;> simp [Matrix.one_apply,e]

variable [Nonempty ι]
namespace Block
variable (p : Block ι)

def correction : Mat ι →ₗ[ℂ] Mat ι :=
  (1/2:ℝ) • (∑ j, p.w j • (p.U j).comp ((D (p.s j)).comp (p.T j)))

lemma correction_apply (X : Mat ι) :
    p.correction X = (1/2:ℝ) • ∑ j, p.w j • p.U j (D (p.s j) (p.T j X)) := by
  simp [correction,LinearMap.sum_apply]

def velocity (i : Fin 4) : Mat ι →ₗ[ℂ] Mat ι :=
  (D (p.s i)).comp (p.T i + p.correction)

lemma velocity_apply (i : Fin 4) (X : Mat ι) :
    p.velocity i X = D (p.s i) (p.T i X +
      (1/2:ℝ) • (∑ j, p.w j • p.U j (D (p.s j) (p.T j X)))) := by
  simp only [velocity,LinearMap.comp_apply,LinearMap.add_apply,correction_apply]

lemma velocity_sum (X : Mat ι) : ∑ i, p.w i • p.velocity i X = X - E X := by
  have he : ∑ i, p.w i • D (p.s i) (p.correction X) = 0 := by
    simpa only [W_apply,O_apply] using p.W_O (p.correction X)
  simp only [velocity,LinearMap.comp_apply,LinearMap.add_apply,map_add,smul_add,
    Finset.sum_add_distrib,p.lift,he,add_zero]

lemma velocity_tangent (i : Fin 4) (X : Mat ι) :
    p.s i * p.velocity i X + p.velocity i X * p.s i = 0 := by
  rw [velocity_apply,add_comm,D_anticomm (p.sq i)]

lemma velocity_star (i : Fin 4) (X : Mat ι) :
    p.velocity i (star X) = star (p.velocity i X) := by
  have h (j : Fin 4) : D (p.s j) (p.T j (star X)) = star (D (p.s j) (p.T j X)) := by
    rw [star_T,map_neg,D_star (p.self _),neg_neg]
  have hc : p.correction (star X) = -star (p.correction X) := by
    simp only [correction_apply,h,p.star_U,star_smul,star_sum,star_trivial (1/2:ℝ),
      star_trivial (p.w _),smul_neg,Finset.sum_neg_distrib]
  simp only [velocity,LinearMap.comp_apply,LinearMap.add_apply,h,hc,map_add,map_neg,
    D_star (p.self _),star_add,neg_neg]

variable (hs : ∀ i, bar (p.s i) = p.s i)
include hs in
lemma bar_R (X : Mat ι) : bar (p.R X) = p.R (bar X) := by
  have he (Y : Mat ι) : bar (p.lap Y) = p.lap (bar Y) := by
    simp only [lap_apply,map_add,bar_E,map_sum,bar_D _ (hs _)]
  apply p.lap_injective
  rw [← he,lap_R,lap_R]

include hs in
lemma bar_T (i : Fin 4) (X : Mat ι) : bar (p.T i X) = p.T i (bar X) := by
  rw [T_apply,bar_smul,bar_D _ (hs i),p.bar_R hs,T_apply]

include hs in
lemma bar_U (i : Fin 4) (X : Mat ι) : bar (p.U i X) = p.U i (bar X) := by
  rw [U_apply,bar_smul,p.bar_R hs,bar_D _ (hs i),U_apply]

include hs in
lemma bar_velocity (i : Fin 4) (X : Mat ι) : bar (p.velocity i X) = p.velocity i (bar X) := by
  simp only [velocity_apply,bar_D _ (hs _),map_add,p.bar_T hs,bar_smul,map_sum,p.bar_U hs]

end Block

variable {n : ℕ}

lemma cplx_injective : Function.Injective (cplx (n := n)) := by
  intro X Y h
  ext i j
  exact Complex.ofReal_injective (congrFun (congrFun h i) j)

lemma bar_cplx (X : Rigid.Mat n) : bar (cplx X) = cplx X := by
  ext i j
  simp [bar_apply,cplx_apply]

lemma star_cplx (X : Rigid.Mat n) : star (cplx X) = cplx Xᵀ := by
  ext i j
  simp [cplx_apply]

lemma cplx_real {X : Mat (Rigid.Site n)} (h : bar X = X) : cplx (X.map Complex.re) = X := by
  ext i j
  exact Complex.conj_eq_iff_re.mp (congrFun (congrFun h i) j)

private lemma rotateS_sq (U : Rigid.Mat n) (hU : Uᵀ*U = 1) (i : Fin 4) :
    (Uᵀ*sPhys n i*U) * (Uᵀ*sPhys n i*U) = 1 := by
  rw [mul_assoc,← mul_assoc U,← mul_assoc U,mul_eq_one_comm.mp hU,one_mul,
    ← mul_assoc,mul_assoc Uᵀ,Band.sPhys_sq,mul_one,hU]

omit [Nonempty ι] in
private lemma rotateS_commute (U : Mat ι) (hu : star U * U = 1)
    (p : Block ι) (X : Mat ι) (hc : ∀ i, Commute X (star U * p.s i * U)) :
    ∃ c : ℂ, X = c • 1 := by
  have hv := mul_eq_one_comm.mp hu
  have h (i : Fin 4) : Commute (U * X * star U) (p.s i) := by
    change U * X * star U * p.s i = p.s i * (U * X * star U)
    have he := congrArg (fun Y => U * Y * star U) (hc i).eq
    simpa only [mul_assoc,show ∀ Z, U*(star U*Z) = Z from fun Z => by
      rw [← mul_assoc,hv,one_mul],hv,mul_one] using he
  obtain ⟨c,e⟩ := p.irreducible _ h
  refine ⟨c,?_⟩
  have he := congrArg (fun Y => star U * Y * U) e
  change star U * (U * X * star U) * U = star U * (c • (1 : Mat ι)) * U at he
  rw [← mul_assoc,← mul_assoc,hu,one_mul,mul_assoc,hu,mul_one,mul_smul_comm,mul_one,smul_mul_assoc,hu] at he
  exact he

def rotateBlock (U : Rigid.Mat n) (hU : Uᵀ * U = 1) : Block (Rigid.Site n) where
  s i := cplx (Uᵀ * sPhys n i * U)
  w _ := 1
  b := bPhys n
  weights _ := one_pos
  self i := cplx_self _ (by rw [transpose_mul,transpose_mul,Band.sPhys_symm,
    transpose_transpose,mul_assoc])
  sq i := by rw [← map_mul,rotateS_sq U hU,map_one]
  tr i := by
    rw [cplx_trace,trace_mul_cycle,mul_eq_one_comm.mp hU,one_mul,
      ← Complex.ofReal_pow]
    exact (congrArg Complex.ofReal (realS_trace (Rigid.caseII n) i)).trans Complex.ofReal_one
  balance := by
    simp only [one_smul,← map_sum,← Finset.sum_mul,← Finset.mul_sum,
      Band.sPhys_sum,mul_smul_comm,smul_mul_assoc,mul_one,hU,map_smul,map_one]
  irreducible X h := by
    have he : star (cplx U) * cplx U = 1 := by rw [star_cplx,← map_mul,hU,map_one]
    refine rotateS_commute (cplx U) he (ofWeights (Rigid.caseII n)) X (fun i => ?_)
    rw [star_cplx]
    change Commute X (cplx Uᵀ * cplx (sPhys n i) * cplx U)
    rw [← map_mul,← map_mul]
    exact h i

def velR (U : Rigid.Mat n) (hU : Uᵀ * U = 1) (i : Fin 4) :
    Rigid.Mat n →ₗ[ℝ] Rigid.Mat n :=
  Complex.reLm.mapMatrix.comp
    ((((rotateBlock U hU).velocity i).restrictScalars ℝ).comp cplx.toLinearMap)

lemma velR_cplx (U : Rigid.Mat n) (hU : Uᵀ * U = 1) (i : Fin 4) (X : Rigid.Mat n) :
    cplx (velR U hU i X) = (rotateBlock U hU).velocity i (cplx X) := by
  apply cplx_real (X := (rotateBlock U hU).velocity i (cplx X))
  rw [(rotateBlock U hU).bar_velocity (fun _ => bar_cplx _),bar_cplx]

lemma velR_symm (U : Rigid.Mat n) (hU : Uᵀ * U = 1) (i : Fin 4) (X : Rigid.Mat n)
    (hX : Xᵀ = X) : (velR U hU i X)ᵀ = velR U hU i X := by
  apply cplx_injective
  rw [← star_cplx,velR_cplx,← Block.velocity_star,star_cplx,hX]

lemma velR_tangent (U : Rigid.Mat n) (hU : Uᵀ * U = 1) (i : Fin 4) (X : Rigid.Mat n) :
    (Uᵀ * sPhys n i * U) * velR U hU i X + velR U hU i X * (Uᵀ * sPhys n i * U) = 0 := by
  apply cplx_injective
  rw [map_add,map_mul,map_mul cplx (velR U hU i X),velR_cplx,map_zero]
  exact (rotateBlock U hU).velocity_tangent i (cplx X)

lemma velR_sum (U : Rigid.Mat n) (hU : Uᵀ * U = 1) (X : Rigid.Mat n) :
    ∑ i, velR U hU i X = X - (X.trace / ((2*n+1:ℕ) : ℝ)) • (1 : Rigid.Mat n) := by
  apply cplx_injective
  rw [map_sum,map_sub,map_smul,map_one]
  have h := (rotateBlock U hU).velocity_sum (cplx X)
  have he (i : Fin 4) : (rotateBlock U hU).w i = 1 := rfl
  simp only [he,one_smul] at h
  simp_rw [velR_cplx]
  rw [h,E_apply,cplx_trace]
  congr 1
  ext j k
  simp [Rigid.Site,Complex.real_smul]

end SynchronousBinary.Tsirelson.Physical
