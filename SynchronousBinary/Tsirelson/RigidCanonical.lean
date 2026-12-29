import SynchronousBinary.Tsirelson.RigidIrreducible

/-! The canonical real block acts irreducibly on complex Euclidean space.
Together with the Hilbert-space classification, this gives both existence
and uniqueness up to simultaneous unitary equivalence in Lemma 7.1. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
noncomputable section
namespace SynchronousBinary.Tsirelson.Rigid
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

lemma complexify_star (M : Mat n) : complexify (star M) = star (complexify M) := by
  ext i j
  simp [complexify]

lemma canonical_symmetry {M : Mat n} (h : IsSelfAdjoint M) (hs : M*M=1) :
    IsSelfAdjoint (canonical M) ∧ canonical M*canonical M=1 := by
  let f := Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Site n)
  change IsSelfAdjoint (f (complexify M)) ∧ f (complexify M) * f (complexify M) = 1
  constructor
  · apply IsSelfAdjoint.map
    rw [IsSelfAdjoint,←complexify_star,h.star_eq]
  · rw [←map_mul]
    have he : complexify M*complexify M = 1 := by
      change Complex.ofRealHom.mapMatrix M * Complex.ofRealHom.mapMatrix M = _
      rw [←map_mul,hs,map_one]
    rw [he,map_one]

lemma canonical_defect (p : Weights n) :
    Defect p (canonical p.first.S) (canonical p.first.T)
      (canonical p.second.S) (canonical p.second.T) = 0 := by
  let f := (Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Site n)).toStarAlgHom
  have hs :
      (p.u • complexify p.first.S + p.v • complexify p.first.T) +
        (p.w • complexify p.second.S + p.z • complexify p.second.T) = p.b • 1 := by
    have hp := congrArg (complexify (n:=n)) p.block_sum
    ext i j
    have he := congrArg (fun X : Matrix (Site n) (Site n) ℂ => X i j) hp
    by_cases hij : i=j <;> simpa [complexify,Complex.real_smul,Matrix.one_apply,hij] using he
  have he := congrArg f hs
  simp only [map_add,map_real,map_one] at he
  exact sub_eq_zero.mpr he

lemma preserves_projection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {K : Submodule ℂ H} [K.HasOrthogonalProjection] {S : Op H}
    (hs : IsSelfAdjoint S) (h : Preserves K S) : Commute K.starProjection S := by
  apply ContinuousLinearMap.ext
  intro x
  change K.starProjection (S x) = S (K.starProjection x)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (h _ (K.starProjection_apply_mem x))
  intro y hy
  rw [←map_sub,←ContinuousLinearMap.adjoint_inner_right,
    ←ContinuousLinearMap.star_eq_adjoint,hs.star_eq]
  exact Submodule.starProjection_inner_eq_zero _ _ (h _ hy)

theorem canonical_irred (p : Weights n) :
    Irred (canonical p.first.S) (canonical p.first.T)
      (canonical p.second.S) (canonical p.second.T) := by
  intro K _ hs ht hu hv
  let f := Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Site n)
  have h {M : Mat n} (ha : IsSelfAdjoint M) (hM : M*M=1) (hm : Preserves K (canonical M)) :
      Commute (f.symm K.starProjection) (complexify M) := by
    have hc := preserves_projection (canonical_symmetry ha hM).1 hm
    change Commute K.starProjection (f (complexify M)) at hc
    simpa only [f.symm_apply_apply] using hc.map f.symm
  obtain ⟨c,he⟩ := p.scalar_commutant (f.symm K.starProjection)
    (h p.first.S_selfAdjoint p.first.S_sq hs) (h p.first.T_selfAdjoint p.first.T_sq ht)
    (h p.second.S_selfAdjoint p.second.S_sq hu) (h p.second.T_selfAdjoint p.second.T_sq hv)
  have hp : K.starProjection = c • (1 : Op (Space n)) := by
    have e := congrArg f he
    rwa [f.apply_symm_apply,map_smul,map_one] at e
  by_cases hc : c = 0
  · left
    apply bot_unique
    intro y hy
    have hfix : K.starProjection y = y := Submodule.starProjection_eq_self_iff.mpr hy
    rw [hp,hc,zero_smul] at hfix
    rw [Submodule.mem_bot]
    exact hfix.symm
  · right
    apply top_unique
    intro y _
    have hmem := K.starProjection_apply_mem y
    rw [hp] at hmem
    change c • y ∈ K at hmem
    simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using K.smul_mem c⁻¹ hmem

end SynchronousBinary.Tsirelson.Rigid
