import SynchronousBinary.Tsirelson.RigidTracePolar
import SynchronousBinary.MatrixConditionalExpectation

/-! The concrete matrix form of the three ingredients for Lemma 7.3.
Transport the finite factor proof along the standard Euclidean representation. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid.LinearRepair
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open MatrixAnalysis VonNeumannFactor

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem Repairable.pullback (f : A ≃⋆ₐ[ℂ] B)
    (τ : A →ₚ[ℂ] ℂ) (σ : B →ₚ[ℂ] ℂ) (h : ∀ x, σ (f x) = τ x) (hs : Repairable σ) :
    Repairable τ := by
  have hn (x : A) : ‖τ.toPreGNS x‖ = ‖σ.toPreGNS (f x)‖ := by
    have he : sq τ x = sq σ (f x) := by
      rw [sq_trace,sq_trace,tr,tr,←map_star,←map_mul,h]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  refine ⟨?_,?_,?_,?_⟩
  · intro a b
    rw [← h,← h (b*a),map_mul f,map_mul f,hs.cyclic]
  · intro x hx
    obtain ⟨p,hp,hp'⟩ := hs.round (f x) (map_nonneg f hx)
    refine ⟨f.symm p,hp.map f.symm,?_⟩
    rw [hn,hn (x*x-x),map_sub f,map_sub f,map_mul,f.apply_symm_apply]
    exact hp'
  · intro x
    obtain ⟨u,hu,hv,he⟩ := hs.polar (f x)
    refine ⟨f.symm u,?_,?_,?_⟩
    · rw [← map_star,← map_mul,hu,map_one]
    · rw [← map_star,← map_mul,hv,map_one]
    · rw [hn,hn (star x*x-1),map_sub f,map_sub f,map_one,map_mul,map_star,f.apply_symm_apply]
      exact he
  · intro p q hp hq
    obtain ⟨u,hu,hv,he⟩ := hs.compare _ _ (hp.map f) (hq.map f)
    refine ⟨f.symm u,?_,?_,?_⟩
    · rw [← map_star,← map_mul,hu,map_one]
    · rw [← map_star,← map_mul,hv,map_one]
    · rw [hn,map_sub,map_mul,map_mul,map_star,f.apply_symm_apply,← h,← h q]
      exact he

def full (d : ℕ) : VonNeumannAlgebra (EuclideanSpace ℂ (Fin d)) where
  toStarSubalgebra := ⊤
  centralizer_centralizer' :=
    Set.Subset.antisymm (Set.subset_univ _) Set.subset_centralizer_centralizer

def coordinates (d : ℕ) : (full d).toStarSubalgebra ≃⋆ₐ[ℂ] CMatrix d :=
  (StarAlgEquiv.ofBijective (full d).toStarSubalgebra.subtype
    ⟨Subtype.val_injective,fun x => ⟨⟨x,by trivial⟩,rfl⟩⟩).trans Matrix.toEuclideanCLM.symm

variable {d : ℕ}

lemma matrix_scalar [NeZero d] (Z : CMatrix d) (hc : ∀ a : CMatrix d, Commute Z a) :
    Z=Z 0 0 • (1:CMatrix d) := by
  ext i j
  have h := congrArg (fun X : CMatrix d => X 0 j) (hc (Matrix.single 0 i 1)).eq
  change (Z*(Matrix.single 0 i 1 : CMatrix d)) 0 j = ((Matrix.single 0 i 1 : CMatrix d)*Z) 0 j at h
  rw [Matrix.single_mul_apply_same,one_mul] at h
  by_cases hj : j=i
  · subst j
    rw [Matrix.mul_single_apply_same,mul_one] at h
    rw [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,h]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj] at h
    rw [Matrix.smul_apply,Matrix.one_apply_ne (Ne.symm hj),smul_zero,h]

lemma full_factor (d : ℕ) [NeZero d] : IsFactor (full d) := by
  intro z hz
  let f := coordinates d
  have h (a : CMatrix d) : Commute (f z) a := by
    obtain ⟨b,rfl⟩ := f.surjective a
    exact (hz b).map f
  refine ⟨f z 0 0,f.injective ?_⟩
  change f z = f (_ • _)
  rw [map_smul f,map_one f]
  exact matrix_scalar _ h

def matrixTrace (d : ℕ) : CMatrix d →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ ((d:ℂ)⁻¹ • Matrix.traceLinearMap (Fin d) ℂ ℂ) (by
    intro x hx
    change 0 ≤ (d:ℂ)⁻¹*x.trace
    rw [← div_eq_inv_mul]
    exact normalizedTrace_nonneg x hx)

lemma matrixTrace_eq (x : CMatrix d) : matrixTrace d x = normalizedTrace x := by
  change (d:ℂ)⁻¹*x.trace = x.trace/d
  rw [div_eq_inv_mul]

lemma matrixTrace_norm (x : CMatrix d) : ‖(matrixTrace d).toPreGNS x‖ = hsNorm x := by
  have h : sq (matrixTrace d) x = (normalizedTrace (star x*x)).re := by
    rw [sq_trace,tr,matrixTrace_eq]
  rw [hsNorm_eq_sqrt_trace,← Matrix.star_eq_conjTranspose,← h,sq,Real.sqrt_sq (norm_nonneg _)]

theorem repairable_matrix (d : ℕ) [NeZero d] : Repairable (matrixTrace d) := by
  let f := coordinates d
  let τ := matrixTrace d
  let σ : (full d).toStarSubalgebra →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀ (τ.toLinearMap.comp f.toAlgEquiv.toLinearEquiv.toLinearMap)
      (fun _ h => τ.map_nonneg (map_nonneg f h))
  have e (x) : σ x = normalizedTrace (f x) := matrixTrace_eq _
  apply Repairable.pullback f.symm τ σ (by intro x; rw [e,f.apply_symm_apply]; exact (matrixTrace_eq _).symm)
  apply repairable_factor _ (full_factor d) σ
  · intro a b
    rw [e,e,map_mul,map_mul,normalizedTrace_mul_comm]
  · intro a ha
    rw [e,map_mul,map_star,Matrix.star_eq_conjTranspose] at ha
    apply f.injective
    change f a = f 0
    rw [map_zero,← hsNorm_eq_zero_iff,hsNorm_eq_sqrt_trace,ha,Complex.zero_re,Real.sqrt_zero]

end SynchronousBinary.Tsirelson.Rigid.LinearRepair
