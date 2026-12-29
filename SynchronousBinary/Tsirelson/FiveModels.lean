import SynchronousBinary.Tsirelson.FiveReady
import SynchronousBinary.Tsirelson.RestrictedCorner
import SynchronousBinary.Tsirelson.WordShiftModel

/-! The affine test is available after passing to the actual trial corner
and after amplifying it. Keep the ambient factor fixed in both operations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
namespace SynchronousBinary.Tsirelson.ScalarTrace
open ProjectionCorner
open scoped ComplexOrder

def FaceModel (N : Model) := Five.Ready N.space

variable {N T : Model} {p : N.A}

def CornerView.toCorner (V : CornerView N T p) (hp : IsStarProjection p) :
    T.A →⋆ₐ[ℂ] Corner p hp where
  toFun y := ⟨V.incl y,⟨V.incl y,by
    change p * V.incl y * p = V.incl y
    refine (congrArg (fun z : N.A => z * V.incl y * z) V.unit.symm).trans ?_
    rw [← map_mul,one_mul,← map_mul,mul_one]⟩⟩
  map_one' := Subtype.ext V.unit
  map_zero' := Subtype.ext (map_zero V.incl)
  map_mul' a b := Subtype.ext (map_mul V.incl a b)
  map_add' a b := Subtype.ext (map_add V.incl a b)
  map_star' a := Subtype.ext (map_star V.incl a)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    apply Subtype.ext
    change V.incl (c • 1) = c • p
    rw [map_smul,V.unit]

theorem CornerView.face_model (V : CornerView N T p) (hp : IsStarProjection p)
    (ht : 0 < N.real p) (h : FaceModel N) : FaceModel T := by
  rcases h with ha | ⟨F,hf,tests,mem⟩
  · exact .inl (V.tested hp ht ha)
  have hn : N.τ p ≠ 0 := fun e => ht.ne' (congrArg Complex.re e)
  have hne : p ≠ 0 := fun e => hn (e ▸ map_zero _)
  obtain ⟨Z,hz,g,_,hg⟩ := mem.corner hf N.faithful p hp hne
  refine .inr ⟨F,hf,tests,hz.of_map ⟨g.comp (V.toCorner hp),fun a => ?_⟩⟩
  change Z.tr (g (V.toCorner hp a)) = T.τ a
  rw [hg]
  change N.τ (V.incl a) / N.τ p = _
  rw [V.trace,mul_div_cancel_left₀ _ hn]

theorem face_corners : HasCorners FaceModel := by
  intro N h p hp ht
  obtain ⟨T,_,⟨V⟩⟩ := tracial_corners N trivial p hp ht
  exact ⟨T,V.face_model hp ht h,⟨V⟩⟩

theorem face_amplifications : HasAmplifications FaceModel := by
  intro N ha k hk
  obtain ⟨G,gn,gi,gc,V,θ,q,h1,tr,faithful,normal,_,diag⟩ :=
    amplification_model N.M N.τ N.unit N.tr N.faithful N.normal k hk
  let T : Model := ⟨G,V,θ,h1,tr,faithful,normal⟩
  refine ⟨T,q.symm.toStarAlgHom,?_,fun X => ?_⟩
  · have hb : Five.Ready (N.space.amp k hk) := Five.Ready.amp ha k hk
    let φ := (N.space.matrixEquiv k hk).toStarAlgHom.comp q.toStarAlgHom
    refine hb.of_map (Y := T.space) ⟨φ,fun x => ?_⟩
    change (N.space.amp k hk).tr (N.space.matrixEquiv k hk (q x)) = θ x
    rw [Restricted.Space.matrix_trace]
    exact (div_eq_iff (by exact_mod_cast hk.ne' : (k:ℂ) ≠ 0)).mpr
      ((diag x).symm.trans (mul_comm _ _))
  · change (k : ℂ) * θ (q.symm X) = ∑ i, N.τ (X i i)
    simpa only [q.apply_symm_apply] using diag (q.symm X)

end SynchronousBinary.Tsirelson.ScalarTrace
