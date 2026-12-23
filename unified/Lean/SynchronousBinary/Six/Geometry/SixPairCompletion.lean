import SynchronousBinary.Six.Analysis.SixGenericPolar

/-! Complete the generic polar block at the residual endpoints inside the actual
factor. Equal traces match the ±δ faces. Exactly the trace excess at +1 is left
unpaired; this is a projection, not a claim of equality of spectra. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
namespace SynchronousBinary.Six.Front
open VonNeumannOrder VonNeumannFactor VonNeumannProjection
open scoped ComplexOrder CStarAlgebra Ring
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (M : VonNeumannAlgebra V)

private theorem equiv_face (fac : IsFactor M) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ)
    (tr : ∀ x y, τ (x*y)=τ (y*x)) (faith : ∀ a,τ (star a*a)=0 → a=0)
    (x y : M.toStarSubalgebra) (hx : IsStarProjection x) (hy : IsStarProjection y) (ht : (τ x).re=(τ y).re) :
    ∃ U : PartialIsometry M, U.initial=x ∧ U.final=y := by
  have eq : τ y=τ x := by rw [projection_trace_eq_real M τ y hy,projection_trace_eq_real M τ x hx,ht]
  obtain ⟨v,i,f,tri⟩ := equal_trace_projection_equivalence M fac τ tr faith y x hy hx eq
  exact ⟨⟨v,tri⟩,i,f⟩

private theorem joins_eigen (H : M.toStarSubalgebra) (U : PartialIsometry M) (a : ℝ)
    (ix : H⁺*U.initial=a • U.initial) (fy : H⁻*U.final=a • U.final) : U.val*H⁺=H⁻*U.val := by
  have xi : U.initial*H⁺ = a • U.initial := by simpa only [star_mul,(CFC.posPart_nonneg H).isSelfAdjoint.star_eq,
    U.initial_projection.isSelfAdjoint.star_eq,star_smul,star_trivial] using congrArg star ix
  calc _ = U.val*(U.initial*H⁺) := by rw [←mul_assoc,U.mul_initial]
       _ = a • U.val := by rw [xi,mul_smul_comm,U.mul_initial]
       _ = H⁻*(U.final*U.val) := by rw [←mul_assoc,fy,smul_mul_assoc,U.final_mul]
       _ = _ := by rw [U.final_mul]

/-- Complete the companion polar isometry. Its trace identities and the two
corner blocks are simultaneously witnessed by the same `v`. -/
theorem completed_pair (fac : IsFactor M) (τ : M.toStarSubalgebra →ₚ[ℂ] ℂ) (dif : Diffuse M)
    (norm : NormalOnProjections M τ) (tr : ∀ x y, τ (x*y)=τ (y*x)) (faith : ∀ x,τ (star x*x)=0 → x=0)
    (p q : M.toStarSubalgebra) (hp : IsStarProjection p) (hq : IsStarProjection q) (δ α : ℝ)
    (d0 : 0<δ) (d1 : δ<1) (a0 : 0≤α) (m₀ : (τ (p+q-1)).re=0) (m₁ : (τ (p-q)).re=α) :
    let H := biased p q δ; let C := companion p q δ
    ∃ (D : Sides H) (f : M.toStarSubalgebra) (v : PartialIsometry M), D.E=support M H⁺ ∧ D.F=support M H⁻ ∧
      IsStarProjection f ∧ f ≤ D.E ∧ (τ f).re=α ∧ H⁺*f=f ∧
      v.initial=D.E-f ∧ v.final=D.F ∧ v.val*H⁺=H⁻*v.val ∧ v.val*CFC.abs (D.F*C*D.E)=D.F*C*D.E ∧
      D.E*C*D.E=δ • (H⁻¹ʳ*D.E) ∧ D.F*C*D.F=δ • (H⁻¹ʳ*D.F) := by
  let H := biased p q δ; let C := companion p q δ; let Z := C-δ • H⁻¹ʳ
  have sh := biased_selfAdjoint p q hp hq δ
  obtain ⟨unit,sc,_,_,_,_,_,_⟩ := pair_relations p q hp hq δ d0 d1
  let D := signSides M H sh unit
  let ρ := realPartTrace τ.toLinearMap
  obtain ⟨B,BS,_,anti,equal,diff⟩ := pair_faces M ρ (fun x y => congrArg Complex.re (tr x y)) p q hp hq δ α d0 d1 m₀ m₁
  obtain ⟨_,_,blockE,blockF,g,gi,gf,gW,inter,sw⟩ := generic_polar M H C B.S D sh sc unit δ BS anti
  have ev1 : H*B.e=(1:ℝ) • B.e := by rw [one_smul]; exact B.posOne
  have ev2 : H*B.f=(-1:ℝ) • B.f := by simpa only [neg_one_smul] using B.negOne
  have ep := D.on_positive_eigen sh B.eP 1 one_pos ev1
  have fp := D.on_negative_eigen sh B.fP 1 one_pos ev2
  have up := D.on_positive_eigen sh B.uP δ d0 B.posDelta
  have vp := D.on_negative_eigen sh B.vP δ d0 B.negDelta
  have splitE : D.E-D.E*B.S=B.e+B.u := by
    calc _ = D.E*(1-B.S) := by rw [mul_sub,mul_one]
         _ = _ := by rw [← B.covers,mul_add,mul_add,mul_add,ep.1,fp.2,up.1,vp.2]; abel
  have splitF : D.F-D.F*B.S=B.f+B.v := by
    calc _ = D.F*(1-B.S) := by rw [mul_sub,mul_one]
         _ = _ := by rw [← B.covers,mul_add,mul_add,mul_add,ep.2,fp.1,up.2,vp.1]; abel
  have sel (z : M.toStarSubalgebra) (hz : IsStarProjection z) (le : z ≤ 1-B.S) : B.S*z=0 := by
    have eq := (hz.le_iff_mul_eq_right B.sP.one_sub).mp le
    rw [sub_mul,one_mul,sub_eq_self] at eq; exact eq
  have se : B.S*B.e=0 := sel _ B.eP (by rw [←B.covers]; exact ((le_add_of_nonneg_right B.fP.nonneg).trans (le_add_of_nonneg_right B.uP.nonneg)).trans (le_add_of_nonneg_right B.vP.nonneg))
  have sf : B.S*B.f=0 := sel _ B.fP (by rw [←B.covers]; exact ((le_add_of_nonneg_left B.eP.nonneg).trans (le_add_of_nonneg_right B.uP.nonneg)).trans (le_add_of_nonneg_right B.vP.nonneg))
  have su : B.S*B.u=0 := sel _ B.uP (by rw [←B.covers]; exact (le_add_of_nonneg_left (add_nonneg B.eP.nonneg B.fP.nonneg)).trans (le_add_of_nonneg_right B.vP.nonneg))
  have sv : B.S*B.v=0 := sel _ B.vP (by rw [←B.covers]; exact le_add_of_nonneg_left (add_nonneg (add_nonneg B.eP.nonneg B.fP.nonneg) B.uP.nonneg))
  have hfpos : 0 ≤ ρ B.f := (Complex.nonneg_iff.mp (τ.map_nonneg B.fP.nonneg)).1
  obtain ⟨f,hf,fe,ht⟩ := exists_subprojection_trace M τ dif norm B.e B.eP α a0 (by change α ≤ ρ B.e; linarith only [diff,hfpos])
  have ef := (hf.le_iff_mul_eq_right B.eP).mp fe
  have hsub := hf.sub_of_mul_eq_right B.eP ef
  have hs : B.S*f=0 := by calc _=B.S*(B.e*f) := by rw [ef]
                                _=_ := by rw [←mul_assoc,se,zero_mul]
  have eE := B.eP.le_of_mul_eq_right D.eproj ep.1
  have hHf : H*f=f := by calc _=H*(B.e*f) := by rw [ef]
                               _=f := by rw [←mul_assoc,B.posOne,ef]
  obtain ⟨w₁,wi,wf⟩ := equiv_face M fac τ tr faith (B.e-f) B.f hsub B.fP (by change ρ (B.e-f) = ρ B.f; rw [map_sub]; change ρ B.e-(τ f).re = ρ B.f; linarith only [diff,ht])
  obtain ⟨w₂,ui,uf⟩ := equiv_face M fac τ tr faith B.u B.v B.uP B.vP equal
  have act₁ : w₁.val*H⁺=H⁻*w₁.val := by
    apply joins_eigen M H w₁ 1
    · rw [wi]; have ev : H*(B.e-f)=(1:ℝ) • (B.e-f) := by rw [mul_sub,B.posOne,hHf,one_smul]
      simpa using (parts_on_eigen sh hsub 1 ev).1
    · rw [wf]; simpa using (parts_on_eigen sh B.fP (-1) ev2).2
  have act₂ : w₂.val*H⁺=H⁻*w₂.val := by
    apply joins_eigen M H w₂ δ
    · rw [ui]; simpa only [posPart_eq_self.mpr d0.le] using (parts_on_eigen sh B.uP δ B.posDelta).1
    · rw [uf]; simpa only [negPart_eq_neg.mpr (neg_nonpos.mpr d0.le),neg_neg] using (parts_on_eigen sh B.vP (-δ) B.negDelta).2
  have sepI : w₁.initial*w₂.initial=0 := by
    rw [wi,ui,sub_mul,distinct_eigen_orth sh B.eP.isSelfAdjoint ev1 B.posDelta (ne_of_gt d1),
      distinct_eigen_orth sh hf.isSelfAdjoint (by simpa using hHf : H*f=(1:ℝ) • f) B.posDelta (ne_of_gt d1),sub_self]
  have sepF : w₁.final*w₂.final=0 := by rw [wf,uf]; exact distinct_eigen_orth sh B.fP.isSelfAdjoint ev2 B.negDelta (by linarith)
  obtain ⟨w,ws,wi',wf',_⟩ := w₁.orthogonal_add w₂ sepI sepF
  have giw : g.initial*w.initial=0 := by rw [gi,wi',wi,ui,mul_assoc,mul_add,mul_sub,se,hs,su,sub_zero,add_zero,mul_zero]
  have gfw : g.final*w.final=0 := by rw [gf,wf',wf,uf,mul_assoc,mul_add,sf,sv,add_zero,mul_zero]
  obtain ⟨v,vval,vi,vf,ext⟩ := g.orthogonal_add w giw gfw
  have ini : v.initial=D.E-f := by
    rw [vi,wi',wi,ui,gi]
    calc _ = D.E*B.S+(B.e+B.u)-f := by abel
         _ = _ := by rw [←splitE]; abel
  have fin : v.final=D.F := by rw [vf,wf',wf,uf,gf]; rw [←splitF]; abel
  refine ⟨D,f,v,rfl,rfl,hf,fe.trans eE,ht,?_,ini,fin,?_,?_,blockE,blockF⟩
  · simpa using (parts_on_eigen sh hf 1 (by simpa using hHf)).1
  · rw [vval,ws,add_mul,add_mul,mul_add,mul_add,inter,act₁,act₂]
  · have fix : g.initial*CFC.abs (D.F*C*D.E) = CFC.abs (D.F*C*D.E) := by rw [gi,←sw]; exact support_mul M _
    calc _ = v.val*(g.initial*CFC.abs (D.F*C*D.E)) := by rw [fix]
         _ = _ := by rw [←mul_assoc,ext.2,gW]

end SynchronousBinary.Six.Front
