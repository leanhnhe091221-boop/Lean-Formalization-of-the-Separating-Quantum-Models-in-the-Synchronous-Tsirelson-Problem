import SynchronousBinary.Tsirelson.ResponseHessian

/-! The Moore–Penrose inverse in §§12.1 and 13.1, including existence,
uniqueness and the response formula on a singular real tangent space. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Response
open scoped RealInnerProductSpace
open LinearMap
set_option maxHeartbeats 900000

variable {T Y : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ T] [FiniteDimensional ℝ Y]

/-- The four Penrose equations, with symmetry expressing self-adjointness. -/
structure IsDagger (H J : T →ₗ[ℝ] T) : Prop where
  hjh : ∀ x, H (J (H x)) = H x
  jhj : ∀ x, J (H (J x)) = J x
  hj : (H.comp J).IsSymmetric
  jh : (J.comp H).IsSymmetric

/-- Apply the orthogonal projection onto the range, choose any preimage,
and remove its component in the kernel. -/
theorem dagger_exists (H : T →ₗ[ℝ] T) : ∃ J, IsDagger H J := by
  obtain ⟨B,hB⟩ := H.rangeRestrict.exists_rightInverse_of_surjective H.range_rangeRestrict
  let A := B.comp H.range.orthogonalProjectionOnto.toLinearMap
  let P := H.kerᗮ.starProjection
  let Q := H.range.starProjection
  let J := P.toLinearMap.comp A
  have hA (x : T) : H (A x) = Q x :=
    congrArg Subtype.val (LinearMap.congr_fun hB (H.range.orthogonalProjectionOnto x))
  have hP (x : T) : H (P x) = H x := by
    have hz : H (H.ker.starProjection x) = 0 := H.ker.starProjection_apply_mem x
    rw [show P x = x - H.ker.starProjection x from Submodule.starProjection_orthogonal_val _,
      map_sub,hz,sub_zero]
  have h₁ (x : T) : H (J x) = Q x := (hP (A x)).trans (hA x)
  have hQ (x : T) : Q (H x) = H x := Submodule.starProjection_eq_self_iff.mpr ⟨x,rfl⟩
  have h₂ (x : T) : J (H x) = P x := by
    have hm : A (H x)-x ∈ H.ker := by
      rw [mem_ker,map_sub,hA,hQ,sub_self]
    have hz : P (A (H x)-x) = 0 := by
      unfold P
      rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_eq_self_iff.mpr hm,
        sub_self]
    exact sub_eq_zero.mp ((map_sub P _ _).symm.trans hz)
  refine ⟨J,fun x => (h₁ _).trans (hQ x),?_,?_,?_⟩
  · intro x
    rw [h₂]
    exact Submodule.starProjection_eq_self_iff.mpr (H.kerᗮ.starProjection_apply_mem _)
  · rw [show H.comp J = Q.toLinearMap from LinearMap.ext h₁]
    exact H.range.starProjection_isSymmetric
  · rw [show J.comp H = P.toLinearMap from LinearMap.ext h₂]
    exact H.kerᗮ.starProjection_isSymmetric

variable {H J K : T →ₗ[ℝ] T}

omit [FiniteDimensional ℝ T] in
theorem IsDagger.unique (h : IsDagger H J) (h' : IsDagger H K) : J = K := by
  have hh (x y : T) : ⟪H (J x), y⟫ = ⟪x, H (J y)⟫ := h.hj x y
  have hh' (x y : T) : ⟪H (K x), y⟫ = ⟪x, H (K y)⟫ := h'.hj x y
  have h₁ (x y : T) : ⟪J (H x), y⟫ = ⟪x, J (H y)⟫ := h.jh x y
  have h₂ (x y : T) : ⟪K (H x), y⟫ = ⟪x, K (H y)⟫ := h'.jh x y
  have ha (x : T) : H (J x) = H (K x) := by
    apply ext_inner_right ℝ
    intro y
    calc
      ⟪H (J x), y⟫ = ⟪H (K (H (J x))), y⟫ := by rw [h'.hjh]
      _ = ⟪H (J x), H (K y)⟫ := hh' _ _
      _ = ⟪H (K x), y⟫ := by rw [hh,h.hjh,hh']

  have hb (x : T) : J (H x) = K (H x) := by
    apply ext_inner_right ℝ
    intro y
    calc
      ⟪J (H x), y⟫ = ⟪J (H (K (H x))), y⟫ := by rw [h'.hjh]
      _ = ⟪K (H x), J (H y)⟫ := h₁ _ _
      _ = ⟪K (H x), y⟫ := by rw [h₂,h.hjh,h₂]
  exact LinearMap.ext fun x => by rw [←h.jhj x,ha,hb,h'.jhj]

def dagger (H : T →ₗ[ℝ] T) : T →ₗ[ℝ] T := (dagger_exists H).choose

theorem dagger_spec (H : T →ₗ[ℝ] T) : IsDagger H (dagger H) :=
  (dagger_exists H).choose_spec

variable {L : T →ₗ[ℝ] Y} {W : Y →ₗ[ℝ] T}

/-- The canonical lift solves the normal equations. -/
theorem dagger_lifts (hH : H.IsSymmetric) (hker : H.ker ≤ L.ker) :
    Lifts H L ((dagger H).comp L.adjoint) := by
  obtain ⟨W,hw⟩ := lift_exists hH hker
  intro y
  rw [LinearMap.comp_apply,←hw]
  exact (dagger_spec H).hjh _

theorem dagger_response (hH : H.IsSymmetric) (hker : H.ker ≤ L.ker)
    (hw : Lifts H L W) :
    L.comp W = L.comp ((dagger H).comp L.adjoint) :=
  response_unique hker hw (dagger_lifts hH hker)

end SynchronousBinary.Tsirelson.Response
